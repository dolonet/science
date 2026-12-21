import CostJohnson

namespace Andreev.Direct

theorem large_order_log {m q : ℕ} (hm : 4 ≤ m)
    (large : (m : ℝ)^2 * (Real.logb 2 m)^2 ≤ (q : ℝ)) :
    2 * (m : ℝ)^2 * Real.logb 2 m ≤ (q : ℝ) := by
  have base : (1 : ℝ) < 2 := by norm_num
  have hmReal : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have logFour : Real.logb 2 4 = 2 := by
    calc
      Real.logb 2 4 = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by norm_num
      _ = 2 := by
        rw [Real.logb_pow (by norm_num), Real.logb_self_eq_one base]
        norm_num
  have logLower : 2 ≤ Real.logb 2 m := by
    calc
      2 = Real.logb 2 4 := logFour.symm
      _ ≤ Real.logb 2 m := Real.logb_le_logb_of_le base (by norm_num) hmReal
  have logNonneg : 0 ≤ Real.logb 2 m := by linarith
  calc
    2 * (m : ℝ)^2 * Real.logb 2 m =
        ((m : ℝ)^2 * Real.logb 2 m) * 2 := by ring
    _ ≤ ((m : ℝ)^2 * Real.logb 2 m) * Real.logb 2 m :=
      mul_le_mul_of_nonneg_left logLower (mul_nonneg (sq_nonneg _) logNonneg)
    _ = (m : ℝ)^2 * (Real.logb 2 m)^2 := by ring
    _ ≤ q := large

theorem factorial_log_upper {m : ℕ} (hm : 2 ≤ m) :
    Real.logb 2 (m-1).factorial ≤ (m : ℝ) * Real.logb 2 m := by
  have base : (1 : ℝ) < 2 := by norm_num
  have hmReal : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have baseLe : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
  have factorialPos : (0 : ℝ) < (m - 1).factorial := by
    exact_mod_cast Nat.factorial_pos (m - 1)
  have factorialLe : ((m - 1).factorial : ℝ) ≤ (m : ℝ) ^ (m - 1 : ℕ) := by
    calc
      ((m - 1).factorial : ℝ) ≤ ((m - 1 : ℕ) : ℝ) ^ (m - 1 : ℕ) := by
        exact_mod_cast Nat.factorial_le_pow (m - 1)
      _ ≤ (m : ℝ) ^ (m - 1 : ℕ) := by
        exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le m 1) (m - 1)
  calc
    Real.logb 2 (m-1).factorial ≤ Real.logb 2 ((m : ℝ) ^ (m - 1 : ℕ)) :=
      Real.logb_le_logb_of_le base factorialPos factorialLe
    _ = ((m - 1 : ℕ) : ℝ) * Real.logb 2 m := Real.logb_pow (by linarith)
    _ ≤ (m : ℝ) * Real.logb 2 m :=
      mul_le_mul_of_nonneg_right baseLe (Real.logb_nonneg base (by linarith))

end Andreev.Direct

#print axioms Andreev.Direct.large_order_log
#print axioms Andreev.Direct.factorial_log_upper
