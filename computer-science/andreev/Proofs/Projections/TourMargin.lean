import HalfFactorial
import VerifierLimit

namespace Andreev.Cuts

theorem tour_margin (m q k : ℕ) (hm : 3 ≤ m) (low : m ≤ q)
    (support : (m - 1).factorial ≤ q ^ (k + 1))
    (records : 2 ^ (m / 2) ≤ q ^ (q - k)) :
    (m : ℝ) ≤ 3 * cutMargin q k := by
  have qGe : (2 : ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have qPos : (0 : ℝ) < q := by linarith
  have base : (1 : ℝ) < 2 := by norm_num
  have log_bound {b : ℕ} (h : 2 ^ (m / 2) ≤ q ^ b) :
      ((m / 2 : ℕ) : ℝ) ≤ (b : ℝ) * Real.logb 2 q := by
    have hReal : (2 : ℝ) ^ (m / 2) ≤ (q : ℝ) ^ b := by exact_mod_cast h
    have logs := Real.logb_le_logb_of_le base (pow_pos (by norm_num) (m / 2)) hReal
    simpa [Real.logb_pow (by norm_num : (0 : ℝ) < 2), Real.logb_pow qPos,
      Real.logb_self_eq_one base] using logs
  have factorialsPos :
      0 < (m / 2 - 1).factorial * (m - m / 2 - 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have supportBound := log_bound
    ((Nat.le_mul_of_pos_right (2 ^ (m / 2)) factorialsPos).trans
      ((half_factorial m hm).trans support))
  have recordBound := log_bound records
  push_cast at supportBound
  have halfBound : ((m / 2 : ℕ) : ℝ) ≤ cutMargin q k := by
    rw [cutMargin, min_mul_of_nonneg _ _ (Real.logb_nonneg base (base.le.trans qGe))]
    exact le_min supportBound recordBound
  have roundBound : (m : ℝ) ≤ 3 * ((m / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ 3 * (m / 2) by omega)
  linarith

end Andreev.Cuts

#print axioms Andreev.Cuts.tour_margin
