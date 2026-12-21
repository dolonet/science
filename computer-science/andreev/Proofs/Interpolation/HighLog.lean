import WideBudget

namespace Andreev.Bit

theorem high_log {q : ℕ} (hq : 2 ≤ q) : Real.logb 2 q ≤ 4 * Real.sqrt q := by
  have hqReal : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlogTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith only [h]
  have hlogQ := Real.log_le_rpow_div (show (0 : ℝ) ≤ q by linarith)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at hlogQ
  rw [Real.logb, div_le_iff (by linarith : 0 < Real.log 2)]
  calc
    Real.log q ≤ 2 * Real.sqrt q := by linarith
    _ = (4 * Real.sqrt q) * (1 / 2) := by ring
    _ ≤ (4 * Real.sqrt q) * Real.log 2 := by gcongr

#print axioms Andreev.Bit.high_log

end Andreev.Bit
