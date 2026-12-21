import CostMargin

namespace Andreev.Cuts

/-- The first power strictly above the threshold is at most p times the threshold. -/
theorem cost_first {p : ℕ} (hp : 2 ≤ p) {α η : ℝ} (pos : 0 < α) (he : 0 < η) (s : ℕ) :
    ∃ h : ℕ, let T := ((s : ℝ) + 2) ^ (1 / α + η)
             T < ((p ^ h : ℕ) : ℝ) ∧ ((p ^ h : ℕ) : ℝ) ≤ p * T ∧
               ∀ j : ℕ, j < h → ((p ^ j : ℕ) : ℝ) ≤ T := by
  let T := ((s : ℝ) + 2) ^ (1 / α + η)
  have threshold : 1 ≤ T := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) s])
    (le_of_lt (by positivity))
  have base : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  obtain ⟨n, below, above⟩ := exists_nat_pow_near threshold base
  refine ⟨n + 1, ?_⟩
  change T < ((p ^ (n + 1) : ℕ) : ℝ) ∧ ((p ^ (n + 1) : ℕ) : ℝ) ≤ p * T ∧
    ∀ j : ℕ, j < n + 1 → ((p ^ j : ℕ) : ℝ) ≤ T
  simp only [Nat.cast_pow]
  refine ⟨above, ?_, fun j hj => ?_⟩
  · rw [pow_succ, mul_comm ((p : ℝ) ^ n)]
    exact mul_le_mul_of_nonneg_left below (Nat.cast_nonneg p)
  · exact (pow_le_pow_right (le_of_lt base) (Nat.le_of_lt_succ hj)).trans below

end Andreev.Cuts

#print axioms Andreev.Cuts.cost_first
