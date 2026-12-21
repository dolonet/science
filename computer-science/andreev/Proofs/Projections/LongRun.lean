import CircularRun

namespace Andreev.Direct

theorem long_run {n a b : ℕ} (hn : 0 < n) (ha : a < 2*n)
    (hab : a+n ≤ b) (hb : b ≤ a+2*n) (P : ℕ → Prop)
    (h : ∀ i, i < 2*n → (P i ↔ InRun (2*n) a b i)) :
    (∀ i, i < n → P i ∨ P (i+n)) ∧ Circular n (fun i => P i ∧ P (i+n)) := by
  constructor
  · intro i hi
    rw [h i (by omega), h (i+n) (by omega)]
    unfold InRun
    omega
  · by_cases hlt : a < n
    · refine ⟨a, b-n, hlt, by omega, by omega, fun i hi => ?_⟩
      change (P i ∧ P (i+n)) ↔ InRun n a (b-n) i
      rw [h i (by omega), h (i+n) (by omega)]
      unfold InRun
      omega
    · refine ⟨a-n, b-2*n, by omega, by omega, by omega, fun i hi => ?_⟩
      change (P i ∧ P (i+n)) ↔ InRun n (a-n) (b-2*n) i
      rw [h i (by omega), h (i+n) (by omega)]
      unfold InRun
      omega

#print axioms Andreev.Direct.long_run

end Andreev.Direct
