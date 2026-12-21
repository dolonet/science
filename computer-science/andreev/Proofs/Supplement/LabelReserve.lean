import LogMargin

namespace Andreev.Trace

theorem reserve (A : ℕ) : ∃ N : ℕ, ∀ {p h q m : ℕ},
    2 ≤ p → q = p^h → N ≤ q → (m : ℝ) ≤ A * Real.sqrt q →
      3 * (m + (h - 1) * m + (h - 1) * m) ≤ 2 * q - 2 := by
  obtain ⟨L, hL⟩ := Andreev.Network.log_margin (r := 1 / 6) (by norm_num)
  refine ⟨max L (max 2 ((6 * A)^4)), ?_⟩
  intro p h q m hp hq hN hm
  have hq₂ : 2 ≤ q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hh : 1 ≤ h := by
    by_contra! hsmall
    have : h = 0 := by omega
    simp [this] at hq
    omega
  have hq₀ : (0 : ℝ) ≤ q := by positivity
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hhlog : (h : ℝ) ≤ Real.logb 2 q := by
    rw [← mul_one (h : ℝ), ← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      ← Real.logb_pow (by norm_num : (0 : ℝ) < 2)]
    apply (Real.logb_le_logb (by norm_num) (by positivity) hqpos).2
    rw [hq, Nat.cast_pow]
    exact pow_le_pow_left (by norm_num) hp₂ _
  have hlogs := hL q ((le_max_left _ _).trans hN)
  rw [show (3 : ℝ) * (1 / 6) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hlogs
  have hsq : (h : ℝ)^2 ≤ Real.sqrt q := by
    have := pow_le_pow_left (show (0 : ℝ) ≤ h by positivity) hhlog 2
    nlinarith
  have hA : ((6 : ℝ) * A)^2 ≤ Real.sqrt q := by
    apply (Real.le_sqrt (by positivity) hq₀).2
    rw [← pow_mul]
    exact_mod_cast
      ((le_max_right 2 ((6 * A)^4)).trans ((le_max_right _ _).trans hN))
  -- The two square bounds control the product of the coefficient and the height.
  have hcross : 6 * (A : ℝ) * h ≤ Real.sqrt q := by
    nlinarith [sq_nonneg ((6 : ℝ) * A - h)]
  have hprod : 6 * (h * m) ≤ q := by
    have h₁ := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 6 * h by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hcross (Real.sqrt_nonneg q)
    rw [← pow_two, Real.sq_sqrt hq₀] at h₂
    exact_mod_cast (show (6 : ℝ) * (h * m) ≤ q by linarith)
  have hsum : m + (h - 1) * m = h * m := by
    calc
      m + (h-1)*m = (1 + (h - 1)) * m := by rw [Nat.add_mul, one_mul]
      _ = h * m := by rw [Nat.add_comm, Nat.sub_add_cancel hh]
  have hsub : (h - 1) * m ≤ h * m := Nat.mul_le_mul_right m (Nat.sub_le _ _)
  rw [hsum]
  calc
    3 * (h * m + (h - 1) * m) ≤ 3 * (h * m + h * m) :=
      Nat.mul_le_mul_left 3 (Nat.add_le_add_left hsub _)
    _ ≤ 2 * q - 2 := by omega

end Andreev.Trace

#print axioms Andreev.Trace.reserve
