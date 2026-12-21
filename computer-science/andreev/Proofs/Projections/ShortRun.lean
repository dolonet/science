import CircularRun

namespace Andreev.Direct

theorem short_run {n a b : ℕ} (hn : 0 < n) (ha : a < 2*n) (hab : a ≤ b)
    (hb : b ≤ a+n) (P : ℕ → Prop)
    (h : ∀ i, i < 2*n → (P i ↔ InRun (2*n) a b i)) :
    (∀ i, i < n → ¬ (P i ∧ P (i+n))) ∧ Circular n (fun i => P i ∨ P (i+n)) := by
  constructor
  · intro i hi
    rw [h i (by omega), h (i+n) (by omega)]
    unfold InRun
    omega
  · by_cases hal : a < n
    · refine ⟨a, b, hal, hab, hb, fun i hi => ?_⟩
      change (P i ∨ P (i+n)) ↔ _
      rw [h i (by omega), h (i+n) (by omega)]
      unfold InRun
      omega
    · refine ⟨a-n, b-n, by omega, by omega, by omega, fun i hi => ?_⟩
      change (P i ∨ P (i+n)) ↔ _
      rw [h i (by omega), h (i+n) (by omega)]
      unfold InRun
      omega

#print axioms Andreev.Direct.short_run

end Andreev.Direct
