import CostJohnson

namespace Andreev.VNP

open DG285.Plane

/-- Above an explicit threshold, both sides of the degree window have size at least
the cube root of the field order. -/
theorem johnson_gap_of_large {q k : ℕ} (hq : 64^6 ≤ q)
    (hj : johnson q ≤ k) (hk : k ≤ q / 3) :
    (q : ℝ) ^ ((1 : ℝ)/3) ≤ min ((k : ℝ)+1) ((q : ℝ)-k) := by
  have hqTwo : 2 ≤ q := by norm_num at hq; omega
  have hqPos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  let x := (q : ℝ) ^ ((1 : ℝ)/6)
  have hx : 64 ≤ x := by
    have hc : (64 : ℝ)^6 ≤ q := by exact_mod_cast hq
    have h := Real.rpow_le_rpow (by positivity) hc (by norm_num : (0 : ℝ) ≤ 1/6)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64)] at h
    norm_num at h
    exact h
  have hpow (m : ℕ) : x ^ m = (q : ℝ) ^ ((1 : ℝ)/6 * m) := by
    rw [Real.rpow_mul hqPos.le, Real.rpow_natCast]
  have hqEq : x^6 = q := by rw [hpow]; norm_num
  have hroot : x^2 = (q : ℝ) ^ ((1 : ℝ)/3) := by rw [hpow]; norm_num
  have hlogTwo : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hlogUpper : Real.logb 2 q ≤ 12 * x := by
    unfold Real.logb
    apply (div_le_iff (by linarith : 0 < Real.log 2)).mpr
    calc
      Real.log q ≤ x / (1/6) := Real.log_le_rpow_div hqPos.le (by norm_num)
      _ = (12 * x) * (1/2) := by ring
      _ ≤ (12 * x) * Real.log 2 := mul_le_mul_of_nonneg_left hlogTwo (by linarith)
  have hlogNonneg : 0 ≤ Real.logb 2 q :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ q by omega))
  rw [← hroot]
  apply le_min
  · by_contra! hsmall
    have hcap : 4 * (↑(k + 1) : ℝ)^2 * Real.logb 2 q < q := calc
      _ ≤ 4 * (x^2)^2 * (12 * x) := by
        push_cast
        gcongr
      _ = x^5 * 48 := by ring
      _ < x^5 * x := mul_lt_mul_of_pos_left (by linarith) (pow_pos (by linarith) _)
      _ = q := by rw [← pow_succ, hqEq]
    have hnext := (Andreev.Cost.johnson_test hqTwo).mpr hcap
    omega
  · have hkReal : 3 * (k : ℝ) ≤ q := by exact_mod_cast (show 3 * k ≤ q by omega)
    have hxFour : (2 : ℝ) ≤ x^4 :=
      (by norm_num : (2 : ℝ) ≤ 64^4).trans (pow_le_pow_left (by norm_num) hx 4)
    have hdouble : 2 * x^2 ≤ q := calc
      _ ≤ x^4 * x^2 := mul_le_mul_of_nonneg_right hxFour (sq_nonneg _)
      _ = q := by rw [← pow_add, hqEq]
    linarith

theorem johnson_gap : ∃ N : ℕ, ∀ q k : ℕ, N ≤ q → johnson q ≤ k → k ≤ q / 3 →
    (q : ℝ) ^ ((1 : ℝ)/3) ≤ min ((k : ℝ)+1) ((q : ℝ)-k) :=
  ⟨64^6, fun _ _ => johnson_gap_of_large⟩

end Andreev.VNP

#print axioms Andreev.VNP.johnson_gap_of_large
#print axioms Andreev.VNP.johnson_gap
