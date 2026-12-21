import JohnsonGap

namespace Andreev.Modular

/-- At the logarithmic cutoff, both sides of the degree window contain at least
the cube root of the field order once the order is at least 216. -/
theorem ratio_gap_of_large {q : ℕ} (hq : 216 ≤ q) :
    let k := ⌊(q : ℝ) / Real.logb 2 q⌋₊
    (q : ℝ) ^ ((1 : ℝ)/3) ≤ min ((k : ℝ)+1) ((q : ℝ)-k) := by
  let x := (q : ℝ) ^ ((1 : ℝ)/3)
  have hqReal : (216 : ℝ) ≤ q := by exact_mod_cast hq
  have hqPos : (0 : ℝ) < q := by linarith
  have hcube : x ^ 3 = q := by
    change ((q : ℝ) ^ ((1 : ℝ)/3)) ^ (3 : ℕ) = q
    rw [← Real.rpow_natCast, ← Real.rpow_mul hqPos.le]
    norm_num
  have hx : 6 ≤ x := by
    have hc : (6 : ℝ)^3 ≤ (q : ℝ) := calc
      (6 : ℝ)^3 = 216 := by norm_num
      _ ≤ (q : ℝ) := hqReal
    have h := Real.rpow_le_rpow (by positivity) hc (by norm_num : (0 : ℝ) ≤ 1/3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)] at h
    norm_num at h
    exact h
  have hxNonneg : 0 ≤ x := by linarith
  have hlogTwo : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hlogUpper : Real.logb 2 q ≤ 6 * x := by
    unfold Real.logb
    apply (div_le_iff (by linarith : 0 < Real.log 2)).mpr
    calc
      Real.log q ≤ x / (1/3) := Real.log_le_rpow_div hqPos.le (by norm_num)
      _ = (6 * x) * (1/2) := by ring
      _ ≤ (6 * x) * Real.log 2 := mul_le_mul_of_nonneg_left hlogTwo (by positivity)
  have hlogLower : 2 ≤ Real.logb 2 q := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) hqPos).mpr
    rw [Real.rpow_two]
    linarith
  have hlogPos : 0 < Real.logb 2 q := by linarith
  apply le_min
  · have hleft : x ≤ (q : ℝ) / Real.logb 2 q := by
      apply (le_div_iff hlogPos).mpr
      calc
        x * Real.logb 2 q ≤ x * (6 * x) := mul_le_mul_of_nonneg_left hlogUpper hxNonneg
        _ = 6 * x^2 := by ring
        _ ≤ x * x^2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
        _ = q := by rw [← hcube]; ring
    exact hleft.trans (Nat.lt_floor_add_one _).le
  · have hhalf : (q : ℝ) / Real.logb 2 q ≤ q / 2 := by
      apply (div_le_iff hlogPos).mpr
      calc
        (q : ℝ) = (q / 2 : ℝ) * 2 := by ring
        _ ≤ (q / 2 : ℝ) * Real.logb 2 q :=
          mul_le_mul_of_nonneg_left hlogLower (by positivity)
    have hfloor := (Nat.floor_le (div_nonneg hqPos.le hlogPos.le)).trans hhalf
    have hsq : 2 ≤ x^2 := by nlinarith
    have hdouble : 2 * x ≤ q := calc
      2 * x ≤ x^2 * x := mul_le_mul_of_nonneg_right hsq hxNonneg
      _ = q := by rw [← hcube]; ring
    linarith

theorem ratio_gap :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      let k := ⌊(q : ℝ) / Real.logb 2 q⌋₊
      (q : ℝ) ^ ((1 : ℝ)/3) ≤ min ((k : ℝ)+1) ((q : ℝ)-k) :=
  ⟨216, fun _ => ratio_gap_of_large⟩

end Andreev.Modular

#print axioms Andreev.Modular.ratio_gap_of_large
#print axioms Andreev.Modular.ratio_gap
