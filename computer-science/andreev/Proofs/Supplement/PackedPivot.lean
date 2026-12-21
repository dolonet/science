import PackedLogic

namespace Andreev.SixCheck

/-- Auxiliary pivot indices are twelve-bit hints. Only rows of the base
system can be used as sources, regardless of the hints. -/
def preparePivot (w n plan j M : ℕ) :=
  let src := packedRow 12 plan j % n
  if src = j then M else M ^^^ ((1 <<< (w*j)) * packedRow w M src)

def pivotStep (w n d plan j M : ℕ) :=
  packedStep w (packedLanes w (n+d)) j (preparePivot w n plan j M)

def pivotRun (w n d plan : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, M => M
  | steps+1, j, M => pivotRun w n d plan steps (j+1) (pivotStep w n d plan j M)

theorem pivot_append (w n d plan before after j M : ℕ) :
    pivotRun w n d plan (before+after) j M =
      pivotRun w n d plan after (j+before) (pivotRun w n d plan before j M) := by
  induction before generalizing j M with
  | zero => simp [pivotRun]
  | succ before ih =>
    simp only [Nat.succ_add,pivotRun,ih,Nat.add_succ]

variable {n d w : ℕ} {P : ℕ → ℕ → Prop}

/-- Only closure under row addition is needed. The validity of the pivot
schedule follows from the test on the resulting matrix. -/
theorem packed_update (hw : 0 < w) {M : ℕ}
    (init : ∀ i, i < n+d → P i (packedRow w M i))
    (add : ∀ i j r s, i < n+d → j < n → P i r → P j s → P i (r ^^^ s))
    {src : ℕ} (hs : src < n) {S : ℕ} (mask : ∀ i, packedRow w S i ≤ 1) :
    ∀ i, i < n+d → P i (packedRow w (M ^^^ (S * packedRow w M src)) i) := by
  intro i hi
  rw [packed_xor,packedRow_product hw (packedRow_lt w M src) mask]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (mask i) with h|h
  · simpa only [h,zero_mul,Nat.xor_zero] using init i hi
  · rw [h,one_mul]
    exact add i src _ _ hi hs (init i hi) (init src (by omega))

theorem prepare_ok (hw : 0 < w) (plan : ℕ) {j M : ℕ} (hj : j < n)
    (init : ∀ i, i < n+d → P i (packedRow w M i))
    (add : ∀ i j r s, i < n+d → j < n → P i r → P j s → P i (r ^^^ s)) :
    ∀ i, i < n+d → P i (packedRow w (preparePivot w n plan j M) i) := by
  dsimp only [preparePivot]
  split
  · exact init
  · apply packed_update hw init add (Nat.mod_lt _ (by omega))
    intro i
    rw [packed_single hw]
    split <;> decide

theorem pivot_invariant (hw : 0 < w) (plan steps j M : ℕ) (bound : j+steps ≤ n)
    (init : ∀ i, i < n+d → P i (packedRow w M i))
    (add : ∀ i j r s, i < n+d → j < n → P i r → P j s → P i (r ^^^ s)) :
    ∀ i, i < n+d → P i (packedRow w (pivotRun w n d plan steps j M) i) := by
  induction steps generalizing j M with
  | zero => exact init
  | succ steps ih =>
    rw [pivotRun]
    apply ih (j+1) _ (by omega)
    have hj : j < n := by omega
    exact packed_update hw (prepare_ok hw plan hj init add) add hj
      (S := let a := (preparePivot w n plan j M >>> j) &&& packedLanes w (n+d)
            a ^^^ (a &&& (1 <<< (w*j)))) (fun i => packed_select hw _ i _ _)

#print axioms pivot_append
#print axioms packed_update
#print axioms prepare_ok
#print axioms pivot_invariant

end Andreev.SixCheck
