import AbsorbLog

namespace Andreev.Cuts

/-- A polynomial field-size bound forces a power-law degree margin for large tours. -/
theorem tour_power {a : ℝ} (ha : 1 < a) :
    ∃ N : ℕ, ∀ m q k : ℕ, N ≤ m → m ≤ q → k < q →
      (q : ℝ) ≤ (m : ℝ)^a → (m : ℝ) ≤ 3 * cutMargin q k →
      (q : ℝ)^(1/(2*a)) ≤ min ((k : ℝ)+1) ((q : ℝ)-k) := by
  have haPos : 0 < a := zero_lt_one.trans ha
  have gap : 1 / (2*a) < 1 / a := by
    rw [← div_div]
    exact div_lt_div_of_pos_right (by norm_num) haPos
  obtain ⟨β, hβLow, hβHigh⟩ := exists_between gap
  obtain ⟨B, hB⟩ := absorb_log hβLow 3
  refine ⟨max 2 B, ?_⟩
  intro m q k hm hmq hk hq hmMargin
  have hTwo : 2 ≤ q := (le_max_left 2 B).trans (hm.trans hmq)
  have hqOne : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hBq : B ≤ q := (le_max_right 2 B).trans (hm.trans hmq)
  by_contra hMargin
  have hAbsorb : 3 * cutMargin q k ≤ (q : ℝ)^β := by
    simpa using hB q k hBq hk (le_of_lt (lt_of_not_ge hMargin))
  have hRoot : (q : ℝ)^(1/a) ≤ m := by
    calc
      (q : ℝ)^(1/a) ≤ ((m : ℝ)^a)^(1/a) :=
        Real.rpow_le_rpow (Nat.cast_nonneg q) hq (by positivity)
      _ = m := by rw [one_div, Real.rpow_rpow_inv (Nat.cast_nonneg m) haPos.ne']
  exact (not_lt_of_ge hRoot) ((hmMargin.trans hAbsorb).trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt hqOne hβHigh))

end Andreev.Cuts

#print axioms Andreev.Cuts.tour_power
