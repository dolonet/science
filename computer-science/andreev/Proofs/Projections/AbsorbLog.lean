import VerifierLimit
import LogMargin

namespace Andreev.Cuts

/-- An exponent gap absorbs the logarithm in the cut bound and any fixed factor. -/
theorem absorb_log {α β : ℝ} (gap : α < β) (D : ℕ) :
    ∃ B : ℕ, ∀ q k : ℕ, B ≤ q → k < q →
      min ((k : ℝ)+1) ((q : ℝ)-k) ≤ (q : ℝ)^α → D * cutMargin q k ≤ (q : ℝ)^β := by
  let r := (β - α) / 6
  have hr : 0 < r := by dsimp [r]; linarith
  have expPos : 0 < 3*r := by positivity
  obtain ⟨N, hN⟩ := Andreev.Network.log_margin hr
  obtain ⟨M, hM⟩ := exists_nat_gt ((D : ℝ) ^ (3*r)⁻¹)
  refine ⟨max 1 (max N M), ?_⟩
  intro q k hq hk hmin
  have qOne : (1 : ℝ) ≤ q := by
    exact_mod_cast (le_max_left 1 (max N M)).trans hq
  have qPos : (0 : ℝ) < q := zero_lt_one.trans_le qOne
  have qN : N ≤ q :=
    (le_max_left N M).trans ((le_max_right 1 (max N M)).trans hq)
  have qM : (M : ℝ) ≤ q := by
    exact_mod_cast (le_max_right N M).trans ((le_max_right 1 (max N M)).trans hq)
  have factor : (D : ℝ) ≤ (q : ℝ)^(3*r) := by
    rw [← Real.rpow_inv_rpow (Nat.cast_nonneg D) expPos.ne']
    exact Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg D) _) (hM.le.trans qM) expPos.le
  have logNonneg : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) qOne
  have logBound : Real.logb 2 q ≤ (q : ℝ)^(3*r) := by
    by_cases small : Real.logb 2 q ≤ 1
    · exact small.trans (Real.one_le_rpow qOne expPos.le)
    · have large : 1 ≤ Real.logb 2 q := le_of_lt (lt_of_not_ge small)
      have square : Real.logb 2 q ≤ (Real.logb 2 q)^2 := by
        simpa [pow_two] using (mul_le_mul_of_nonneg_right large logNonneg)
      exact square.trans ((le_mul_of_one_le_left (sq_nonneg _) (by norm_num)).trans (hN q qN))
  have expSum : α + 3*r + 3*r = β := by dsimp [r]; ring
  calc
    D * cutMargin q k = min ((k : ℝ)+1) ((q : ℝ)-k) * Real.logb 2 q * D := by
      simp only [cutMargin, Nat.cast_sub hk.le]
      ring
    _ ≤ (q : ℝ)^α * (q : ℝ)^(3*r) * (q : ℝ)^(3*r) := by
      apply mul_le_mul (mul_le_mul hmin logBound logNonneg (Real.rpow_nonneg qPos.le _))
        factor (Nat.cast_nonneg D)
      positivity
    _ = (q : ℝ)^β := by rw [← Real.rpow_add qPos, ← Real.rpow_add qPos, expSum]

end Andreev.Cuts

#print axioms Andreev.Cuts.absorb_log
