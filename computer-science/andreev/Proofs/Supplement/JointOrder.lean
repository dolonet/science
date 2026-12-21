import CostJohnson
import FixedFamily

namespace Andreev.Cost
open DG285.Plane

theorem joint_order {s q : ℕ} (hs : 512 ≤ s) (hq : 2 ≤ q)
    (count : (1 / 2 : ℝ) * s * Real.logb 2 s ≤ (johnson q + 1 : ℝ) * Real.logb 2 q) :
    (s : ℝ)^2 * Real.logb 2 s ≤ 12 * q := by
  have hs' : (512 : ℝ) ≤ s := by exact_mod_cast hs
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hb : (1 : ℝ) < 2 := by norm_num
  let ls := Real.logb 2 s
  let lq := Real.logb 2 q
  let k : ℝ := johnson q
  have hls : 0 < ls := Real.logb_pos hb (by linarith)
  have hlq : 0 < lq := Real.logb_pos hb (by linarith)
  change (s : ℝ)^2 * ls ≤ 12 * q
  change (1 / 2 : ℝ) * s * ls ≤ (k + 1) * lq at count
  by_cases hlarge : s^3 ≤ q
  · have hls_le : ls ≤ s := by
      apply (Real.logb_le_iff_le_rpow hb (by linarith)).mpr
      rw [Real.rpow_natCast]
      exact_mod_cast (Nat.lt_two_pow s).le
    have hcube : (s : ℝ)^3 ≤ q := by exact_mod_cast hlarge
    calc
      (s : ℝ)^2 * ls ≤ (s : ℝ)^2 * s := mul_le_mul_of_nonneg_left hls_le (sq_nonneg _)
      _ = (s : ℝ)^3 := by ring
      _ ≤ q := hcube
      _ ≤ 12 * q := by linarith
  · have hq_le : (q : ℝ) ≤ (s : ℝ)^3 := by
      exact_mod_cast (le_of_lt (lt_of_not_ge hlarge))
    have hlq_le : lq ≤ 3 * ls := by
      change Real.logb 2 q ≤ 3 * Real.logb 2 s
      simpa only [Real.logb_pow (by linarith : 0 < (s : ℝ)), Nat.cast_ofNat] using
        Real.logb_le_logb_of_le hb (by linarith : 0 < (q : ℝ)) hq_le
    have hk_nonneg : 0 ≤ k := Nat.cast_nonneg _
    have hscale : (1 / 2 : ℝ) * s ≤ 3 * (k + 1) := by
      apply le_of_mul_le_mul_right _ hls
      calc
        (1 / 2 : ℝ) * s * ls ≤ (k + 1) * lq := count
        _ ≤ (k + 1) * (3 * ls) := mul_le_mul_of_nonneg_left hlq_le (by linarith)
        _ = 3 * (k + 1) * ls := by ring
    have hk : 1 ≤ k := by linarith
    have hcount : (1 / 2 : ℝ) * s * ls ≤ 2 * k * lq :=
      count.trans (mul_le_mul_of_nonneg_right (by linarith only [hk]) hlq.le)
    have hsq := pow_le_pow_left (by positivity : 0 ≤ (1 / 2 : ℝ) * s * ls) hcount 2
    have hcap : 4 * k^2 * lq < (q : ℝ) := (johnson_test hq).mp le_rfl
    have hbound : (s : ℝ)^2 * ls^2 / 4 < q * lq := by
      have := mul_lt_mul_of_pos_right hcap hlq
      nlinarith only [hsq, this]
    have hlast := mul_le_mul_of_nonneg_left hlq_le (by linarith : 0 ≤ (q : ℝ))
    apply le_of_mul_le_mul_right _ hls
    nlinarith only [hbound, hlast]

#print axioms Andreev.Cost.joint_order
end Andreev.Cost
