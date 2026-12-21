import FixedFactor

namespace Andreev.Nonprime

theorem third_bound {p h : ℕ} (hp : 2 ≤ p) (hh : h = 3 ∨ 5 ≤ h) :
    p ^ h ≤ (p ^ ((h - 1) / 2)) ^ 3 := by
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem third_log {p h : ℕ} (hp : 2 ≤ p) :
    (h : ℝ) ≤ Real.logb 2 ((p ^ h : ℕ) : ℝ) := by
  have hpow : 2 ^ h ≤ p ^ h := Nat.pow_le_pow_left hp h
  have hpowReal : (2 : ℝ) ^ h ≤ ((p ^ h : ℕ) : ℝ) := by exact_mod_cast hpow
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpowReal
  simpa [Real.logb_pow (by norm_num : (0 : ℝ) < 2),
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hlog

end Andreev.Nonprime

#print axioms Andreev.Nonprime.third_bound
#print axioms Andreev.Nonprime.third_log
