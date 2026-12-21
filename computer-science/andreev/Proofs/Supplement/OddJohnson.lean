import CostOrder

namespace Andreev.Cost

open DG285.Plane

/-- The strict Johnson cutoff at a square order leaves room for a fixed circuit. -/
theorem odd_johnson {C s p : ℕ} (hs : 2 ≤ s)
    (low : (32 : ℝ) * (C + 1 : ℝ)^2 * s^2 * Real.logb 2 s ≤ ((p^2 : ℕ) : ℝ))
    (high : p^2 ≤ s^4) :
    C*s ≤ p ∧ C*s ≤ johnson (p^2) ∧ C*s ≤ p^2 - johnson (p^2) := by
  obtain ⟨hq, strict, root, _⟩ := sufficient_space hs low high
  have gate : C*s ≤ johnson (p^2) := (johnson_test hq).mpr (by
    simpa only [Nat.cast_mul] using strict)
  have gap := DG29.third (p^2) hq
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg p)] at root
  exact ⟨by exact_mod_cast root, gate, by omega⟩

#print axioms Andreev.Cost.odd_johnson

end Andreev.Cost
