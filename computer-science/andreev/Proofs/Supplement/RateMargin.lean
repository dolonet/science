import RateCheck
import HighMargin

namespace Andreev.Bit

/-- The integer test supplies the real margin used by the high-degree construction. -/
theorem highMargin_of_rateCheck {s q k : ℕ} (h : RateCheck 194016000000 s q k) :
    (194016000000 : ℝ) * s * Real.logb 2 q ≤ highMargin q k := by
  obtain ⟨hq, hneed, hk, hsquare⟩ := h
  have hqReal : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqPos : (0 : ℝ) < q := by linarith
  have hsqrt : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hqPos
  have hgap : 0 ≤ (q : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hk)
  have hlog : Real.logb 2 q ≤ (Nat.log 2 q + 1 : ℕ) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num) hqPos).2
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le
  have hround : (1 : ℝ) ≤ (Nat.log 2 q + 1 : ℕ) := by
    exact_mod_cast (Nat.succ_pos (Nat.log 2 q))
  have hdemand :
      (194016000000 : ℝ) * s * Real.logb 2 q ≤ (rateNeed 194016000000 s q : ℝ) := by
    simp only [rateNeed, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine hlog.trans ?_
    simpa only [one_mul, pow_two] using
      mul_le_mul_of_nonneg_right hround (Nat.cast_nonneg (Nat.log 2 q + 1))
  have hsquareReal :
      ((rateNeed 194016000000 s q : ℝ) * Real.sqrt q) ^ 2 ≤ ((q : ℝ) - k) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hqPos.le, ← Nat.cast_sub hk]
    exact_mod_cast hsquare
  have hproduct : (rateNeed 194016000000 s q : ℝ) * Real.sqrt q ≤ (q : ℝ) - k := by
    have := sq_le_sq.mp hsquareReal
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg hgap] at this
  exact le_min (hdemand.trans (by exact_mod_cast hneed))
    (hdemand.trans ((le_div_iff hsqrt).2 hproduct))

/-- Lower bounds on both sides of the degree window imply the integer test. -/
theorem rateCheck_of_rpow {C s q k : ℕ} {κ γ : ℝ} (hq : 2 ≤ q)
    (_hτ : 0 < min κ (γ - 1 / 2)) (hk : (q : ℝ) ^ κ ≤ (k : ℝ))
    (hgap : (q : ℝ) ^ γ ≤ (q : ℝ) - k)
    (hneed : (rateNeed C s q : ℝ) ≤ (q : ℝ) ^ min κ (γ - 1 / 2)) :
    RateCheck C s q k := by
  have hqReal : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqPos : (0 : ℝ) < q := by linarith
  have hqOne : (1 : ℝ) ≤ q := by linarith
  have hgapNonneg : 0 ≤ (q : ℝ) - k := (Real.rpow_nonneg hqPos.le _).trans hgap
  have hkq : k ≤ q := by
    exact_mod_cast sub_nonneg.mp hgapNonneg
  have hneedK : (rateNeed C s q : ℝ) ≤ (k : ℝ) :=
    hneed.trans ((Real.rpow_le_rpow_of_exponent_le hqOne (min_le_left _ _)).trans hk)
  have hneedGap : (rateNeed C s q : ℝ) ≤ (q : ℝ) ^ (γ - 1 / 2) :=
    hneed.trans (Real.rpow_le_rpow_of_exponent_le hqOne (min_le_right _ _))
  have hproduct : (rateNeed C s q : ℝ) * Real.sqrt q ≤ (q : ℝ) - k := by
    calc
      _ ≤ (q : ℝ) ^ (γ - 1 / 2) * Real.sqrt q :=
        mul_le_mul_of_nonneg_right hneedGap (Real.sqrt_nonneg _)
      _ = (q : ℝ) ^ γ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hqPos, sub_add_cancel]
      _ ≤ (q : ℝ) - k := hgap
  have hsquare := pow_le_pow_left (by positivity :
      0 ≤ (rateNeed C s q : ℝ) * Real.sqrt q) hproduct 2
  rw [mul_pow, Real.sq_sqrt hqPos.le, ← Nat.cast_sub hkq] at hsquare
  exact ⟨hq, by exact_mod_cast hneedK, hkq, by exact_mod_cast hsquare⟩

#print axioms Andreev.Bit.highMargin_of_rateCheck
#print axioms Andreev.Bit.rateCheck_of_rpow

end Andreev.Bit
