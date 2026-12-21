import PointBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Andreev.Network

theorem log_margin {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      2 * (Real.logb 2 q)^2 ≤ (q : ℝ)^(3*r) := by
  let d := r * Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := 2 / d^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (c ^ r⁻¹)
  refine ⟨max 1 N, ?_⟩
  intro q hq
  have hqOne : (1 : ℝ) ≤ q := by
    exact_mod_cast (le_trans (le_max_left 1 N) hq)
  have hqNonneg : (0 : ℝ) ≤ q := zero_le_one.trans hqOne
  have hqN : (N : ℝ) ≤ q := by
    exact_mod_cast (le_trans (le_max_right 1 N) hq)
  have hpow : c ≤ (q : ℝ)^r := by
    calc
      c = (c ^ r⁻¹)^r := (Real.rpow_inv_rpow hc hr.ne').symm
      _ ≤ (q : ℝ)^r :=
        Real.rpow_le_rpow (Real.rpow_nonneg hc _) (hN.le.trans hqN) hr.le
  have hlogb : Real.logb 2 q ≤ (q : ℝ)^r / d := by
    rw [Real.logb, ← div_div]
    exact div_le_div_of_nonneg_right (Real.log_le_rpow_div hqNonneg hr) hlog.le
  have hlogbNonneg : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) hqOne
  calc
    2 * (Real.logb 2 q)^2 ≤ 2 * ((q : ℝ)^r / d)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left hlogbNonneg hlogb 2) (by norm_num)
    _ = c * ((q : ℝ)^r)^2 := by dsimp [c]; ring
    _ ≤ (q : ℝ)^r * ((q : ℝ)^r)^2 :=
      mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    _ = (q : ℝ)^(3*r) := by
      rw [show 3*r = r * (3 : ℝ) by ring, Real.rpow_mul hqNonneg]
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      ring

end Andreev.Network

#print axioms Andreev.Network.log_margin
