import Grid.WriterRunEmit
import Grid.WriterRunCounter

/-! BookTape's directory fields, emitted directly in their required
order. The loop retains only one cell address. The width pass uses the
same halving schedule as the existing binary-width routine. -/
namespace Grid.WriterRun.Directory
open Grid.Complexity.Stream Grid.CircuitRun Program

private def sized {w : ℕ} : ℕ → ℕ → ℕ → Program w ℕ
  | 0,_,c => save [RegLocal.word w c] (.done c)
  | k+1,n,c =>
    let called := atomic (bank [RegLocal.word w n,RegLocal.word w c,RegLocal.word w (k+1)])
      (fun _ => if n = 0 then none else some (n/2,c+1))
    called.thenDo (fun s => match s with
      | none => save [RegLocal.word w c] (.done c)
      | some (n,c) => sized k n c)

private theorem sized_value {w : ℕ} (k n c : ℕ) (hn : n < 2^k) :
    (@sized w k n c).value = countWidth n c := by
  induction k generalizing n c with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    rw [countWidth]
    rfl
  | succ k ih =>
    rw [sized, value_then, value_atomic, countWidth]
    by_cases hz : n = 0
    · simp [hz, value]
    · have hpos : 0 < n := Nat.pos_of_ne_zero hz
      have hh : n/2 < 2^k := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        exact hn
      simp only [hz, if_false, hpos, dite_true]
      exact ih _ _ hh

def measure {w : ℕ} (n : ℕ) : Program w ℕ := sized w n 0

theorem measure_value {w : ℕ} (n : ℕ) (h : n < 2^w) :
    (@measure w n).value = binarySize n := sized_value w n 0 h

private theorem sized_within {w : ℕ} (k n c : ℕ) : Within (@sized w k n c) (3*w) := by
  induction k generalizing n c with
  | zero =>
    apply widen (save_within [RegLocal.word w c] (done_within c))
    simp
    omega
  | succ k ih =>
    rw [sized]
    apply then_within
    · simpa using atomic_within (bank [RegLocal.word w n,RegLocal.word w c,RegLocal.word w (k+1)])
        (fun _ => if n = 0 then none else some (n/2,c+1))
    · split
      · apply widen (save_within [RegLocal.word w c] (done_within c))
        simp
        omega
      · exact ih _ _

theorem measure_within {w : ℕ} (n : ℕ) : Within (@measure w n) (3*w) := sized_within w n 0

def fields {σ : Type} {w : ℕ} (put : Put σ) : List ℕ → σ → Program w σ
  | [],s => .done s
  | x::xs,s => (save (xs.map (RegLocal.word w)) (Emit.unary put x s)).thenDo (fields put xs)

theorem fields_value {σ : Type} {w : ℕ} (put : Put σ) (xs : List ℕ) (s : σ) :
    (@fields σ w put xs s).value = xs.foldl (fun s j => RowBridge.putUnary put j s) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [fields, value_then, value_save, Emit.unary_value, ih, List.foldl_cons]

theorem fields_within {σ : Type} {w : ℕ} (put : Put σ) (xs : List ℕ) (s : σ) :
    Within (@fields σ w put xs s) (xs.length*w+1) := by
  induction xs generalizing s with
  | nil => exact widen (done_within s) (Nat.zero_le _)
  | cons x xs ih =>
    apply then_within
    · simpa only [List.length_map,List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul,Nat.add_assoc] using
        save_within (xs.map (RegLocal.word w)) (Emit.unary_within put x s)
    · apply widen (ih _)
      simp only [List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
      omega

def send {σ : Type} {w : ℕ} (put : Put σ) (B terms n cw : ℕ) (s : σ) (hn : n < 2^w) :
    Program w (Option σ) :=
  (save [RegLocal.word w n,RegLocal.word w cw]
    (fields put [B,terms,1,n,cw] s)).thenDo (fun s =>
      save [RegLocal.word w n,RegLocal.word w cw]
        (Counter.over (fun _ => []) (fun s i =>
          (Emit.digits put cw (i.val+1) s).thenDo (fun s => .done (some s))) hn s))

theorem send_value {σ : Type} {w : ℕ} (put : Put σ) (B terms n : ℕ) (s : σ) (hn : n < 2^w) :
    (send put B terms n (RowBridge.headerWidth n) s hn).value =
      some (RowBridge.putDirectory put B terms n s) := by
  simp only [send, value_then, value_save, Counter.over_value, fields_value]
  rw [wholeLoop_spec _ (fun s i => writeDigits put (i.val+1) (RowBridge.headerWidth n) s) _ _ (by
    intro s i
    change some ((Emit.digits (w:=w) put (RowBridge.headerWidth n) (i.val+1) s).value) = _
    rw [Emit.digits_value])]
  simp only [RowBridge.putDirectory, Grid.TimeCircuit.forGates_spec, List.foldl_cons, List.foldl_nil]

theorem send_within {σ : Type} {w : ℕ} (put : Put σ) (B terms n cw : ℕ) (s : σ)
    (hn : n < 2^w) (hcw : cw ≤ w) : Within (send put B terms n cw s hn) (12*w+1) := by
  apply then_within
  · apply widen (save_within _ (fields_within put _ s))
    simp
    omega
  · apply widen (save_within _ (Counter.over_within _ _ _ _ 0 (3*w) (by simp) ?_))
    · simp
      omega
    · intro u i
      apply then_within (Emit.digits_within put cw (i.val+1) u hcw)
      exact widen (done_within _) (Nat.zero_le _)

end Grid.WriterRun.Directory
