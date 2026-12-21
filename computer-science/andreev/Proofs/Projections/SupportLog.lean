import CostJohnson

namespace Andreev.Direct

open DG285.Plane Andreev.Cost

theorem support_log {m q k : ℕ} (hq : 2 ≤ q)
    (bound : (m-1).factorial ≤ q^(k+1)) :
    Real.logb 2 (m-1).factorial ≤ ((k : ℝ)+1) * Real.logb 2 q := by
  have pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have fpos : (0 : ℝ) < (m-1).factorial := by exact_mod_cast Nat.factorial_pos _
  have h : ((m-1).factorial : ℝ) ≤ (q : ℝ)^(k+1) := by exact_mod_cast bound
  simpa only [Real.logb_pow pos, Nat.cast_add, Nat.cast_one] using
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) fpos h

theorem support_johnson (q : ℕ) (hq : 2 ≤ q) :
    ((johnson q : ℝ)+1) * Real.logb 2 q ≤
      (1/2 : ℝ) * Real.sqrt ((q : ℝ) * Real.logb 2 q) + Real.logb 2 q := by
  have logpos := Real.logb_pos (by norm_num : (1 : ℝ) < 2)
    (show (1 : ℝ) < q by exact_mod_cast hq)
  have cap := (johnson_test hq).mp (le_refl (johnson q))
  have square : (2 * (johnson q : ℝ) * Real.logb 2 q)^2 ≤ (q : ℝ) * Real.logb 2 q := by
    calc
      _ = 4 * (johnson q : ℝ)^2 * Real.logb 2 q * Real.logb 2 q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right cap.le logpos.le
  have h := Real.le_sqrt_of_sq_le square
  linarith

#print axioms support_log
#print axioms support_johnson

end Andreev.Direct
