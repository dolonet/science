import FlagLimitGrowth

namespace Andreev.Cost

private theorem flag_floor_bounds {s t u : ℕ} (hu : 2 ≤ u) (ht : 5*u ≤ t)
    (hs : (2 * ((t + 4) * t)) ^ u ≤ s) :
    let L := s / (t + 4)
    let w := L / t
    0 < w ∧ L+t*w+1+L*(t+1) ≤ s ∧
      (1 - 1 / (u : ℝ)) * s ≤ (L : ℝ) * t ∧
      s ≤ 2 * ((t+4)*t) * w := by
  let L := s / (t+4)
  let w := L / t
  change 0 < w ∧ L+t*w+1+L*(t+1) ≤ s ∧
    (1 - 1 / (u : ℝ)) * s ≤ (L : ℝ) * t ∧ s ≤ 2 * ((t+4)*t) * w
  have htpos : 0 < t := by omega
  have hdpos : 0 < (t+4)*t := by positivity
  have hD : t+4 ≤ 2*((t+4)*t) := by
    calc
      t+4 = 1*((t+4)*1) := by simp
      _ ≤ 2*((t+4)*t) := by gcongr <;> omega
  have hsquare : (t+4)^2 ≤ s :=
    ((Nat.pow_le_pow_left hD 2).trans (Nat.pow_le_pow_right (by positivity) hu)).trans hs
  have hL : t+4 ≤ L :=
    (Nat.le_div_iff_mul_le (by omega : 0 < t+4)).2 (by simpa only [pow_two] using hsquare)
  have hw : 0 < w := Nat.div_pos (by omega : t ≤ L) htpos
  have htw : t*w ≤ L := by
    rw [mul_comm]
    exact Nat.div_mul_le_self L t
  have hfloor : L*(t+4) ≤ s := Nat.div_mul_le_self s (t+4)
  have hnext : s < (L+1)*(t+4) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < t+4)).1 (Nat.lt_succ_self L)
  have hceil : s ≤ L*(t+5) := by
    calc
      s ≤ (L+1)*(t+4) := hnext.le
      _ = L*(t+4) + (t+4) := by ring
      _ ≤ L*(t+4) + L := Nat.add_le_add_left hL _
      _ = L*(t+5) := by ring
  refine ⟨hw, ?_, ?_, ?_⟩
  · calc
      L+t*w+1+L*(t+1) ≤ L+L+L+L*(t+1) := by omega
      _ = L*(t+4) := by ring
      _ ≤ s := hfloor
  · have hu2 : (2 : ℝ) ≤ u := by exact_mod_cast hu
    have hu_pos : (0 : ℝ) < u := by linarith only [hu2]
    have hcoeff : (0 : ℝ) ≤ 1 - 1 / (u : ℝ) :=
      sub_nonneg.mpr ((div_le_iff hu_pos).2 (by linarith only [hu2]))
    have htR : 5 * (u : ℝ) ≤ t := by exact_mod_cast ht
    have hratio : (1 - 1 / (u : ℝ)) * ((t : ℝ) + 5) ≤ t := by
      rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
      have hfive : (5 : ℝ) ≤ ((t : ℝ) + 5) / u :=
        (le_div_iff hu_pos).2 (by linarith only [htR])
      linarith only [hfive]
    calc
      (1 - 1 / (u : ℝ)) * s ≤ (1 - 1 / (u : ℝ)) * ((L : ℝ) * ((t : ℝ) + 5)) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hceil) hcoeff
      _ = ((1 - 1 / (u : ℝ)) * ((t : ℝ) + 5)) * L := by ring
      _ ≤ (t : ℝ) * L := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg L)
      _ = (L : ℝ) * t := mul_comm _ _
  · have hw_def : w = s / ((t+4)*t) := Nat.div_div_eq_div_mul _ _ _
    have hnext' : s < (w+1)*((t+4)*t) :=
      (Nat.div_lt_iff_lt_mul hdpos).1 (by rw [← hw_def]; exact Nat.lt_succ_self w)
    calc
      s ≤ (w+1)*((t+4)*t) := hnext'.le
      _ ≤ (2*w)*((t+4)*t) := Nat.mul_le_mul_right _ (by omega)
      _ = 2*((t+4)*t)*w := by ring

/-- The ceiling-logarithm parameter choice achieves the full leading term
in the logarithm of the number of flag programs, also after the loss from
translations supported on switches. -/
theorem flag_limit (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ s : ℕ, N ≤ s →
      let t := ⌈Real.logb 2 (s : ℝ)⌉₊
      let L := s / (t+4)
      let w := L / t
      0 < w ∧ L+t*w+1+L*(t+1) ≤ s ∧
      (1-ε) * (s : ℝ) * Real.logb 2 s ≤ (L : ℝ) * t * Real.logb 2 w ∧
      ∀ q : ℕ, s ≤ q →
        (1-ε) * (s : ℝ) * Real.logb 2 s ≤
          (L : ℝ) * t * Real.logb 2 w * (1 - 1 / Real.logb 2 q) := by
  obtain ⟨u, hu⟩ := exists_nat_gt (max (3/ε) 2)
  obtain ⟨hεu, hu2R⟩ := max_lt_iff.mp hu
  have hu2 : 2 ≤ u := by exact_mod_cast hu2R.le
  have hu_pos : (0 : ℝ) < u := by linarith only [hu2R]
  let a := 1 - 1/(u : ℝ)
  have ha0 : 0 ≤ a := sub_nonneg.mpr ((div_le_iff hu_pos).2 (by linarith only [hu2R]))
  have ha1 : a ≤ 1 := sub_le_self _ (one_div_nonneg.mpr hu_pos.le)
  have hε : 3 / (u : ℝ) ≤ ε :=
    (div_le_iff hu_pos).2 (le_of_lt (by linarith only [(div_lt_iff he).mp hεu]))
  have hpow : 1-ε ≤ a^3 := by
    have hlower := one_add_mul_sub_le_pow (by linarith only [ha0] : -1 ≤ a) 3
    dsimp [a] at hlower ⊢
    norm_num at hlower
    simp only [div_eq_mul_inv, one_mul] at hε ⊢
    linarith only [hε, hlower]
  obtain ⟨N, hN2, hN⟩ := flag_log_growth u (5*u)
  refine ⟨N, hN2, ?_⟩
  intro s hs
  let t := ⌈Real.logb 2 (s : ℝ)⌉₊
  let L := s / (t+4)
  let w := L / t
  let D := 2*((t+4)*t)
  obtain ⟨ht, hDpower⟩ := hN s hs
  obtain ⟨hw, budget, hrows, hwidth⟩ := flag_floor_bounds hu2 ht hDpower
  have hD : 2 ≤ D := Nat.le_mul_of_pos_right _ (by
    have htpos : 0 < t := by change 5*u ≤ t at ht; omega
    positivity)
  have hslog : 0 ≤ Real.logb 2 (s : ℝ) := (Real.logb_pos (by norm_num)
    (by exact_mod_cast (show 1 < s by omega))).le
  have hlogs (q : ℕ) (hq : s ≤ q) :
      a * Real.logb 2 s ≤ Real.logb 2 (w : ℝ) ∧
      a ≤ 1 - 1 / Real.logb 2 q := log_losses hu2 hD hDpower hq hw hwidth
  have hcount : a^2 * (s : ℝ) * Real.logb 2 s ≤ (L : ℝ)*t*Real.logb 2 w := by
    rw [show a^2 * (s : ℝ) * Real.logb 2 s =
        (a*s) * (a*Real.logb 2 s) by ring]
    exact mul_le_mul hrows ((hlogs s le_rfl).1) (mul_nonneg ha0 hslog) (by positivity)
  have htarget : (1-ε) * (s : ℝ) * Real.logb 2 s ≤ a^3 * s * Real.logb 2 s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)) hslog
  have hscale : a^3 * (s : ℝ) * Real.logb 2 s = (a^2 * s * Real.logb 2 s) * a := by ring
  rw [hscale] at htarget
  have hcount0 : 0 ≤ a^2 * (s : ℝ) * Real.logb 2 s :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hslog
  refine ⟨hw, budget, htarget.trans ?_, ?_⟩
  · simpa only [mul_one] using mul_le_mul hcount ha1 ha0 (hcount0.trans hcount)
  · intro q hq
    exact htarget.trans (mul_le_mul hcount (hlogs q hq).2 ha0 (hcount0.trans hcount))

end Andreev.Cost

#print axioms Andreev.Cost.flag_limit
