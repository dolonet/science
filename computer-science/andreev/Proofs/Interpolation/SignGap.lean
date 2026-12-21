import PowerTest

namespace Andreev.Signs

/-- At the stated sample size the two second moment bounds are incompatible. -/
theorem sign_gap {t d q : ℝ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    (ht : 16 * d * Real.sqrt q ≤ t) :
    d * t * q + 10 * d * Real.sqrt q * t^2 < t * (t-d)^2 := by
  have hr : 1 ≤ Real.sqrt q := by
    simpa using Real.sqrt_le_sqrt hq
  have hq0 : 0 ≤ q := by linarith
  have hd0 : 0 < d := by linarith
  have hd1 := le_mul_of_one_le_right hd0.le hr
  have htd : 16 * d ≤ t := by linarith
  have ht0 : 0 < t := by linarith only [htd, hd0]
  have first : 256 * (d*q) ≤ t^2 := by
    have low := mul_le_mul_of_nonneg_right (show d ≤ d^2 by nlinarith) hq0
    have upper := pow_le_pow_left (by positivity) ht 2
    rw [mul_pow, Real.sq_sqrt hq0] at upper
    linarith
  have next := mul_le_mul_of_nonneg_right ht ht0.le
  have last := pow_le_pow_left (show 0 ≤ 15*t by positivity)
    (show 15*t ≤ 16*(t-d) by linarith) 2
  have inside : d*q + 10*d*Real.sqrt q*t < (t-d)^2 := by
    nlinarith only [first, next, last, sq_pos_of_pos ht0]
  convert mul_lt_mul_of_pos_left inside ht0 using 1
  ring

#print axioms sign_gap

end Andreev.Signs
