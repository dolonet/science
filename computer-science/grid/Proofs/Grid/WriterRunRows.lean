import Grid.WriterRunEmit

/-! Book rows are written as ordinary bits. At any write only the
remaining references in this term are retained. The next term is
passed separately, preserving order and repeated occurrences. -/
namespace Grid.WriterRun.Rows
open Grid.Complexity.Stream Grid.CircuitRun Program

def addresses {n w : ℕ} (a : List (Fin n)) : List (Word w) := a.map (RegLocal.word w ∘ Fin.val)

@[simp] theorem addresses_length {n w : ℕ} (a : List (Fin n)) :
    (@addresses n w a).length = a.length := by simp [addresses]

def refs {σ : Type} {n w : ℕ} (put : Put σ) (k : ℕ) : List (Fin n) → σ → Program w σ
  | [],s => .done s
  | j::rest,s => (save (addresses rest) (Emit.digits put k j.val s)).thenDo (refs put k rest)

theorem refs_value {σ : Type} {n w : ℕ} (put : Put σ) (k : ℕ) (as : List (Fin n)) (s : σ) :
    (@refs σ n w put k as s).value = RowBridge.putReferences put k s as := by
  induction as generalizing s with
  | nil => rfl
  | cons a t ih => simp only [refs, value_then, value_save, Emit.digits_value, ih,
      RowBridge.putReferences, List.foldl_cons]

theorem refs_within {σ : Type} {n w : ℕ} (put : Put σ) (k : ℕ) (as : List (Fin n)) (s : σ)
    (hk : k ≤ w) : Within (@refs σ n w put k as s) (as.length*w+3*w) := by
  induction as generalizing s with
  | nil => exact widen (done_within _) (Nat.zero_le _)
  | cons a t ih =>
    apply then_within
    · apply widen (save_within (addresses t) (Emit.digits_within put k a.val s hk))
      simp only [addresses_length,List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
      omega
    · apply widen (ih _)
      simp only [List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
      omega

def side {σ : Type} {n w : ℕ} (put : Put σ) (k : ℕ) (tag : Bool) (as : List (Fin n)) (s : σ) :
    Program w σ :=
  (save (addresses as) (Emit.bit put s tag)).thenDo (fun s =>
    (save (addresses as) (Emit.digits put k as.length s)).thenDo (refs put k as))

theorem side_value {σ : Type} {n w : ℕ} (put : Put σ) (k : ℕ) (tag : Bool) (as : List (Fin n)) (s : σ) :
    (@side σ n w put k tag as s).value = RowBridge.putSide put k tag s as := by
  simp only [side,value_then,value_save,Emit.bit_value,Emit.digits_value,refs_value,RowBridge.putSide]

theorem side_within {σ : Type} {n w : ℕ} (put : Put σ) (k : ℕ) (tag : Bool) (as : List (Fin n)) (s : σ)
    (hk : k ≤ w) : Within (@side σ n w put k tag as s) (as.length*w+3*w+1) := by
  apply then_within
  · apply widen (save_within (addresses as) (Emit.bit_within put s tag))
    simp
  · apply then_within
    · apply widen (save_within (addresses as) (Emit.digits_within put k as.length _ hk))
      simp
    · exact widen (refs_within put k as _ hk) (Nat.le_succ _)

def row {σ : Type} {n w : ℕ} (put : Put σ) (k : ℕ) (a : BookTape.RawRow n) (s : σ) : Program w σ :=
  (save (addresses a.1 ++ addresses a.2) (Emit.bit put s true)).thenDo (fun s =>
    (save (addresses a.2) (side put k false a.1 s)).thenDo (side put k true a.2))

theorem row_value {σ : Type} {n w : ℕ} (put : Put σ) (k : ℕ) (a : BookTape.RawRow n) (s : σ) :
    (@row σ n w put k a s).value = RowBridge.putRow put k s a := by
  simp only [row,value_then,value_save,Emit.bit_value,side_value,RowBridge.putRow]

theorem row_within {σ : Type} {n w : ℕ} (put : Put σ) (k : ℕ) (a : BookTape.RawRow n) (s : σ)
    (hk : k ≤ w) (ha : a.1.length+a.2.length ≤ 3) : Within (@row σ n w put k a s) (6*w+1) := by
  have H := Nat.mul_le_mul_right w ha
  rw [Nat.add_mul] at H
  apply then_within
  · apply widen (save_within _ (Emit.bit_within put s true))
    simp only [List.length_append,addresses_length,Nat.add_mul]
    omega
  · apply then_within
    · apply widen (save_within _ (side_within put k false a.1 _ hk))
      simp only [addresses_length]
      omega
    · apply widen (side_within put k true a.2 _ hk)
      have hn := Nat.zero_le (a.1.length*w)
      omega

end Grid.WriterRun.Rows
