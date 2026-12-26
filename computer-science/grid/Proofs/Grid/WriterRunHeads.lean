import Grid.WriterRunDirectory

/-! Read-only input head motion and the initial binary length scan.
The bootstrap counter uses a variable-length digit buffer, before either
source knows its eventual fixed word capacity. -/
namespace Grid.WriterRun.Heads
open Grid.CircuitRun Grid.CircuitTape Program

def bump (rev : List Bool) : List Bool → Program 0 (List Bool)
  | [] => Digits.reverseStep rev [true]
  | false::tail => Digits.reverseStep rev (true::tail)
  | true::tail => (atomic (bank [] (true::tail ++ rev)) (fun _ => false::rev)).thenDo (fun u => bump u tail)

theorem bump_value (rev a : List Bool) : (bump rev a).value = rev.reverse ++ increment a := by
  induction a generalizing rev with
  | nil => rw [bump,Digits.reverseStep_value]; rfl
  | cons b t ih =>
    cases b
    · rw [bump,Digits.reverseStep_value]; rfl
    · simp [bump,ih,increment, List.reverse_cons,List.append_assoc]

theorem bump_within (rev a : List Bool) : Within (bump rev a) (rev.length+a.length+1) := by
  induction a generalizing rev with
  | nil => simpa [bump,Nat.add_comm] using Digits.reverseStep_within (w:=0) rev [true]
  | cons b t ih =>
    cases b
    · apply widen (Digits.reverseStep_within rev (true::t))
      simp only [List.length_cons]
      omega
    · apply then_within
      · apply widen (atomic_within _ _)
        simp only [bank_bits,List.length_nil,zero_mul,zero_add,List.length_append,List.length_cons]
        omega
      · apply widen (ih (false::rev))
        simp only [List.length_cons]
        omega

def count : List Bool → List Bool → Program 0 (List Bool)
  | [], seen => .scope (bank [] seen) (.done seen)
  | _::bits, seen => (bump [] seen).thenDo (count bits)

theorem count_value (bits seen : List Bool) : (count bits seen).value = countInput bits seen := by
  induction bits generalizing seen with
  | nil => rfl
  | cons _ t ih => simp only [count,countInput,value_then,bump_value,List.reverse_nil,List.nil_append,ih]

theorem count_within (bits seen : List Bool) (hc : seen.length ≤ (littleValue seen).size) :
    Within (count bits seen) ((littleValue seen+bits.length).size+1) := by
  induction bits generalizing seen with
  | nil =>
    apply widen (scope_within _ (done_within _))
    simp
    omega
  | cons b t ih =>
    apply then_within
    · apply widen (bump_within [] seen)
      simp only [List.length_nil,zero_add]
      exact Nat.add_le_add_right (hc.trans (Nat.size_le_size (Nat.le_add_right ..))) _
    · rw [bump_value,List.reverse_nil,List.nil_append]
      apply widen (ih _ (increment_fits seen hc))
      rw [increment_value,List.length_cons,Nat.succ_eq_add_one]
      simp only [Nat.add_assoc,Nat.add_comm 1]
      exact le_rfl

private def seekFrom {w : ℕ} : ℕ → LoopState w → List Bool → Program w (Option (RegLocal.Observation w))
  | _,u,[] => save [u.next,u.remaining] (.done (some ⟨none,u.next⟩))
  | 0,u,b::_ => save [u.next,u.remaining] (.done (some ⟨some b,u.next⟩))
  | j+1,u,_::t => bindOption (Counter.advance u) (fun u' => seekFrom j u' t)

private theorem seekFrom_value {w : ℕ} (j : ℕ) (u : LoopState w) (x : List Bool) :
    (seekFrom j u x).value = RegLocal.seekFrom j u x := by
  induction j generalizing u x with
  | zero => cases x <;> rfl
  | succ j ih =>
    cases x with
    | nil => rfl
    | cons b t => simp only [seekFrom,value_bindOption,Counter.advance_value,ih,RegLocal.seekFrom]

private theorem seekFrom_within {w : ℕ} (j : ℕ) (u : LoopState w) (x : List Bool) :
    Within (seekFrom j u x) (5*w+1) := by
  have short (u : LoopState w) (a : Option (RegLocal.Observation w)) : Within (save [u.next,u.remaining] (.done a)) (5*w+1) := by
    apply widen (save_within _ (done_within a))
    simp
    omega
  induction j generalizing u x with
  | zero => cases x <;> exact short _ _
  | succ j ih =>
    cases x with
    | nil => exact short _ _
    | cons b t => exact bindOption_within (Counter.advance_within u) (fun v _ => ih v t)

private def rewind {w : ℕ} : ℕ → Word w → Program w (Option (Word w))
  | 0,a => save [a] (.done (some a))
  | j+1,a => bindOption (save [RegLocal.word w (j+1)] (ALU.sub a (RegLocal.word w 1))) (rewind j)

private theorem rewind_value {w : ℕ} (j : ℕ) (a : Word w) :
    (rewind j a).value = RegLocal.rewind j a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    simp only [rewind,RegLocal.rewind,value_bindOption,value_save,ALU.sub_value,RegLocal.word_eq,ih]

private theorem rewind_within {w : ℕ} (j : ℕ) (a : Word w) : Within (rewind j a) (4*w+1) := by
  induction j generalizing a with
  | zero => apply widen (save_within _ (done_within _)); simp; omega
  | succ j ih =>
    apply bindOption_within
    · apply widen (save_within _ (ALU.sub_within a (RegLocal.word w 1)))
      simp
      omega
    · exact fun b _ => ih b

def read {w : ℕ} (a : Word w) (x : List Bool) : Program w (Option Bool) :=
  bindOption (seekFrom a.value ⟨RegLocal.word w 0,a⟩ x) (fun r =>
    bindOption (.scope (bank [] [r.answer.getD false,r.answer.isSome]) (rewind r.position.value r.position))
      (fun _ => .done r.answer))

theorem read_value {w : ℕ} (a : Word w) (x : List Bool) : (read a x).value = x.get? a.value := by
  rw [← RegLocal.readRestored_exact]
  simp only [read,value_bindOption,seekFrom_value,value_scope,rewind_value,RegLocal.word_eq,
    RegLocal.readRestored,Bind.bind]
  cases RegLocal.seekFrom a.value ⟨Word.ofNat w 0,a⟩ x <;>
    simp only [value_bindOption,value_scope,rewind_value,value,Option.none_bind,Option.some_bind]

theorem read_within {w : ℕ} (a : Word w) (x : List Bool) : Within (read a x) (5*w+3) := by
  apply bindOption_within
  · exact widen (seekFrom_within _ _ _) (by omega)
  · intro r _
    apply bindOption_within
    · apply widen (scope_within _ (rewind_within _ _))
      simp
      omega
    · exact fun _ _ => widen (done_within _) (Nat.zero_le _)

end Grid.WriterRun.Heads
