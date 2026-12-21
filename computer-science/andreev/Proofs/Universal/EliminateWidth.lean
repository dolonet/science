import LowerCatalogue

namespace Andreev.Cost

theorem eliminate_width {s q : ℕ} (hs : 2 ≤ s) (hq : 2 ≤ q)
    (bound : (s : ℝ)^2 * (Real.logb 2 s)^3 < 4 * (q : ℝ) * (Real.logb 2 ((2:ℝ) * q))^2) :
    (s : ℝ)^2 * Real.logb 2 s < 64 * (q : ℝ) := by
  have hsReal : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hqReal : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hsPos : (0 : ℝ) < s := by linarith
  by_cases hqCube : (q : ℝ) ≤ (s : ℝ)^3
  · have hsize : 2 * (q : ℝ) ≤ (s : ℝ)^4 := calc
      2 * (q : ℝ) ≤ 2 * (s : ℝ)^3 := by linarith
      _ ≤ (s : ℝ)^4 := by
        rw [pow_succ, mul_comm 2]
        exact mul_le_mul_of_nonneg_left hsReal (pow_nonneg hsPos.le 3)
    have hlog : Real.logb 2 (2 * q) ≤ 4 * Real.logb 2 s := by
      have h := Real.logb_le_logb_of_le hbase (by linarith : 0 < 2 * (q : ℝ)) hsize
      rw [Real.logb_pow hsPos] at h
      simpa using h
    have hlogNonneg : 0 ≤ Real.logb 2 (2 * q) := Real.logb_nonneg hbase (by linarith)
    have hsLogPos : 0 < Real.logb 2 s := Real.logb_pos hbase (by linarith)
    have hsquare := mul_le_mul hlog hlog hlogNonneg (by positivity : 0 ≤ 4 * Real.logb 2 s)
    have hscaled := mul_le_mul_of_nonneg_left hsquare (by linarith : 0 ≤ 4 * (q : ℝ))
    have hcancel :
        ((s : ℝ)^2 * Real.logb 2 s) * (Real.logb 2 s)^2 <
          (64 * (q : ℝ)) * (Real.logb 2 s)^2 := by
      nlinarith only [bound, hscaled]
    exact lt_of_mul_lt_mul_right hcancel (sq_nonneg _)
  · have hsize : (s : ℝ) ≤ (2 : ℝ)^s := by
      exact_mod_cast (Nat.lt_two_pow s).le
    have hlog : Real.logb 2 s ≤ s := by
      have h := Real.logb_le_logb_of_le hbase hsPos hsize
      rwa [Real.logb_pow (by norm_num : (0 : ℝ) < 2), Real.logb_self_eq_one hbase, mul_one] at h
    calc
      (s : ℝ)^2 * Real.logb 2 s ≤ (s : ℝ)^3 := by
        simpa [pow_succ] using mul_le_mul_of_nonneg_left hlog (sq_nonneg (s : ℝ))
      _ < (q : ℝ) := lt_of_not_ge hqCube
      _ < 64 * (q : ℝ) := by linarith

end Andreev.Cost

#print axioms Andreev.Cost.eliminate_width
