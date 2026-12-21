import CostWidth
import CostLower

namespace Andreev.Modular

open DG285.Plane Andreev.Cost

theorem parity_growth {s q H n : ℕ} (hs : 64 ≤ s) (hH : 1 ≤ H)
    (hn : n+1 = s/2) (hq : n+1 ≤ q)
    (hw : 2^n ≤ (2*H)^(johnson q + 1)) :
    (s : ℝ)^2 * Real.logb 2 s < 32 * (q:ℝ) * (Real.logb 2 ((2:ℝ) * H))^2 := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hq32 : 32 ≤ q := by omega
  have hwidth : (1 : ℝ) < 2 * H := by
    exact_mod_cast (show 1 < 2 * H by omega)
  have hs1 : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have hs4 : (s : ℝ) / 4 ≤ n := by
    have hc : (s : ℝ) ≤ 4 * (n : ℝ) := by
      exact_mod_cast (show s ≤ 4 * n by omega)
    linarith
  have hsq : (s : ℝ) ≤ (q : ℝ)^2 := by
    have h3q : (s : ℝ) ≤ 3 * (q : ℝ) := by
      exact_mod_cast (show s ≤ 3 * q by omega)
    have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
    simpa only [pow_two] using
      h3q.trans (mul_le_mul_of_nonneg_right hq3 (Nat.cast_nonneg q))
  have hhalf : Real.logb 2 s / 2 ≤ Real.logb 2 q := by
    have hl := Real.logb_le_logb_of_le hb (zero_lt_one.trans hs1) hsq
    rw [Real.logb_pow (by exact_mod_cast (show 0 < q by omega) : (0 : ℝ) < q)] at hl
    norm_num at hl
    linarith
  have hnlog : (n : ℝ) ≤ (johnson q + 1 : ℝ) * Real.logb 2 ((2:ℝ) * H) := by
    have h := width_log (L := n) (t := 1) hH (by decide : 0 < 2)
      (by simpa only [mul_one] using hw)
    simpa only [Nat.cast_one, Nat.cast_ofNat, mul_one, Real.logb_self_eq_one hb] using h
  have ha := amplify (johnson_pos hq32) ((johnson_test (by omega : 2 ≤ q)).mp le_rfl)
    (Real.logb_pos hb hwidth) (div_nonneg (Real.logb_pos hb hs1).le (by norm_num)) hhalf
    (by positivity : 0 ≤ (s : ℝ) / 4) (hs4.trans hnlog)
  linarith only [ha]

end Andreev.Modular

#print axioms Andreev.Modular.parity_growth
