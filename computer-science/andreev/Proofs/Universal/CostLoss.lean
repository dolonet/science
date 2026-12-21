import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Andreev.Cost

/-- Bounds for the logarithmic loss from a power bound and a product bound. -/
theorem log_losses {u s q D w : ℕ} (hu : 2 ≤ u) (hD : 2 ≤ D) (hs : D ^ u ≤ s)
    (hq : s ≤ q) (hw : 0 < w) (hc : s ≤ D * w) :
    (1 - 1 / (u : ℝ)) * Real.logb 2 s ≤ Real.logb 2 w ∧
    1 - 1 / (u : ℝ) ≤ 1 - 1 / Real.logb 2 q := by
  have base : (1 : ℝ) < 2 := by norm_num
  have uPos : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have dGe : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have dPos : (0 : ℝ) < D := by linarith
  have wPos : (0 : ℝ) < w := by exact_mod_cast hw
  have powerLe : (D : ℝ) ^ u ≤ s := by exact_mod_cast hs
  have sPos : (0 : ℝ) < s := (pow_pos dPos u).trans_le powerLe
  have productLe : (s : ℝ) ≤ (D : ℝ) * w := by exact_mod_cast hc
  have sizeLe : (s : ℝ) ≤ q := by exact_mod_cast hq
  have powerLog := Real.logb_le_logb_of_le base (pow_pos dPos u) powerLe
  rw [Real.logb_pow dPos] at powerLog
  have productLog := Real.logb_le_logb_of_le base sPos productLe
  rw [Real.logb_mul dPos.ne' wPos.ne'] at productLog
  have logDLe : Real.logb 2 D ≤ Real.logb 2 s / (u : ℝ) := by
    exact (le_div_iff uPos).2 (by simpa only [mul_comm] using powerLog)
  have logDGe : 1 ≤ Real.logb 2 D := by
    simpa only [Real.logb_self_eq_one base] using
      Real.logb_le_logb_of_le base (by norm_num : (0 : ℝ) < 2) dGe
  have uLeLogQ : (u : ℝ) ≤ Real.logb 2 q := by
    calc
      (u : ℝ) ≤ (u : ℝ) * Real.logb 2 D := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left logDGe uPos.le
      _ ≤ Real.logb 2 s := powerLog
      _ ≤ Real.logb 2 q := Real.logb_le_logb_of_le base sPos sizeLe
  constructor
  · rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
    linarith
  · exact sub_le_sub_left (one_div_le_one_div_of_le uPos uLeLogQ) 1

end Andreev.Cost

#print axioms Andreev.Cost.log_losses
