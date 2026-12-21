import TenSize

namespace Andreev.Nonprime

/-- The rounded size and gap have the claimed margins, even after any
fixed rescaling of the square-root and gap terms. -/
theorem tenLossScaled (A B : ℝ) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      2 ≤ tenSize q ∧ tenSize q + 2 ≤ q ∧ 2 * tenGap q ≤ q ∧
      A * Real.sqrt (q : ℝ) < (tenSize q : ℝ)^2 ∧
      B * (tenGap q : ℝ) < tenScale q ^ 3 := by
  let C := max 4 (max (4 * A) (16 * B))
  have hC : (4 : ℝ) ≤ C := le_max_left _ _
  have hA : 4 * A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hB : 16 * B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ ((1 / 10 : ℝ)⁻¹))
  refine ⟨max 2 N, ?_⟩
  intro q hq
  have hqTwo : (2 : ℝ) ≤ q := by
    exact_mod_cast (le_max_left 2 N).trans hq
  have hqN : (N : ℝ) ≤ q := by
    exact_mod_cast (le_max_right 2 N).trans hq
  let x : ℝ := q
  have hx : 0 < x := by dsimp [x]; linarith
  have hxOne : 1 ≤ x := by dsimp [x]; linarith
  have hMargin : ∀ r : ℝ, 1 / 10 ≤ r → C < x ^ r := by
    intro r hr
    calc
      C = (C ^ ((1 / 10 : ℝ)⁻¹)) ^ (1 / 10 : ℝ) :=
        (Real.rpow_inv_rpow (by linarith) (by norm_num)).symm
      _ < x ^ (1 / 10 : ℝ) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith) _) (hN.trans_le hqN) (by norm_num)
      _ ≤ x ^ r := Real.rpow_le_rpow_of_exponent_le hxOne hr
  have hsFour : 4 < x ^ (3 / 10 : ℝ) := hC.trans_lt (hMargin _ (by norm_num))
  have hsUpper : (tenSize q : ℝ) ≤ x ^ (3 / 10 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hx.le _)
  have hsLower : x ^ (3 / 10 : ℝ) / 2 ≤ (tenSize q : ℝ) := by
    have h := Nat.lt_floor_add_one (x ^ (3 / 10 : ℝ))
    change x ^ (3 / 10 : ℝ) < (tenSize q : ℝ) + 1 at h
    linarith
  have hgOne : 1 ≤ x ^ (2 / 3 : ℝ) := Real.one_le_rpow hxOne (by norm_num)
  have hgUpper : (tenGap q : ℝ) ≤ 2 * x ^ (2 / 3 : ℝ) := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg hx.le (2 / 3 : ℝ))
    change (tenGap q : ℝ) < x ^ (2 / 3 : ℝ) + 1 at h
    linarith
  have hLog {y : ℝ} (hy : 2 ≤ y) : 1 ≤ Real.logb 2 y := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hy
  have hSizePlus : (2 : ℝ) ≤ (tenSize q : ℝ) + 2 :=
    le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hScale : (tenSize q : ℝ) ≤ tenScale q := by
    have hFirst := mul_le_mul_of_nonneg_left (hLog hSizePlus)
      (zero_le_two.trans hSizePlus)
    have hProduct : 0 ≤ ((tenSize q : ℝ) + 2) *
        Real.logb 2 ((tenSize q : ℝ) + 2) :=
      mul_nonneg (by positivity) (zero_le_one.trans (hLog hSizePlus))
    have hSecond := mul_le_mul_of_nonneg_left (hLog hqTwo) hProduct
    rw [mul_one] at hFirst hSecond
    exact (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)).trans
      (hFirst.trans hSecond)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : (2 : ℝ) ≤ (tenSize q : ℝ) := by linarith
    exact_mod_cast h
  · have h := mul_lt_mul_of_pos_left (hC.trans_lt (hMargin (7 / 10) (by norm_num)))
      (Real.rpow_pos_of_pos hx (3 / 10 : ℝ))
    rw [← Real.rpow_add hx, show (3 / 10 : ℝ) + 7 / 10 = 1 by norm_num,
      Real.rpow_one] at h
    have h' : (tenSize q : ℝ) + 2 ≤ (q : ℝ) := by
      change _ ≤ x
      linarith
    exact_mod_cast h'
  · have h := mul_lt_mul_of_pos_left (hC.trans_lt (hMargin (1 / 3) (by norm_num)))
      (Real.rpow_pos_of_pos hx (2 / 3 : ℝ))
    rw [← Real.rpow_add hx, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num,
      Real.rpow_one] at h
    have h' : 2 * (tenGap q : ℝ) ≤ (q : ℝ) := by
      change _ ≤ x
      linarith
    exact_mod_cast h'
  · rw [Real.sqrt_eq_rpow]
    change A * x ^ (1 / 2 : ℝ) < (tenSize q : ℝ)^2
    have h := mul_lt_mul_of_pos_left (hA.trans_lt (hMargin (1 / 10) le_rfl))
      (Real.rpow_pos_of_pos hx (1 / 2 : ℝ))
    rw [← Real.rpow_add hx, show (1 / 2 : ℝ) + 1 / 10 = (3 / 10 : ℝ) * (2 : ℕ)
      by norm_num, Real.rpow_mul_natCast hx.le] at h
    have hSquare := pow_le_pow_left (by positivity : 0 ≤ x ^ (3 / 10 : ℝ) / 2) hsLower 2
    nlinarith only [h, hSquare]
  · have hCube := pow_le_pow_left (by positivity : 0 ≤ x ^ (3 / 10 : ℝ) / 2)
      (hsLower.trans hScale) 3
    have h := mul_lt_mul_of_pos_left (hB.trans_lt (hMargin (7 / 30) (by norm_num)))
      (Real.rpow_pos_of_pos hx (2 / 3 : ℝ))
    rw [← Real.rpow_add hx, show (2 / 3 : ℝ) + 7 / 30 = (3 / 10 : ℝ) * (3 : ℕ)
      by norm_num, Real.rpow_mul_natCast hx.le] at h
    by_cases hBnonneg : 0 ≤ B
    · have hGap := mul_le_mul_of_nonneg_left hgUpper hBnonneg
      nlinarith only [hGap, h, hCube]
    · have hGap : B * (tenGap q : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hBnonneg) (by positivity)
      have hScalePos : 0 < tenScale q := by
        exact lt_of_lt_of_le (by positivity) (hsLower.trans hScale)
      exact hGap.trans_lt (pow_pos hScalePos _)

theorem tenLoss :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      2 ≤ tenSize q ∧ tenSize q + 2 ≤ q ∧ 2 * tenGap q ≤ q ∧
      Real.sqrt (q : ℝ) < (tenSize q : ℝ)^2 ∧
      (tenGap q : ℝ) < tenScale q ^ 3 := by
  simpa only [one_mul] using tenLossScaled 1 1

end Andreev.Nonprime

#print axioms Andreev.Nonprime.tenLossScaled
#print axioms Andreev.Nonprime.tenLoss
