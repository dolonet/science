import LogUpper
import CostJohnson

namespace Andreev.Cost

theorem eighteen_gap_of_bounds {ε δ : ℝ} {s k q : ℕ}
    (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 8) (hδε : 48 * δ ≤ ε)
    (hs : 2 ≤ s) (hsδ : 1 ≤ δ * (s : ℝ)) (hsq : s ≤ q)
    (hcap : k ≤ DG285.Plane.johnson q)
    (hcount : (1 - δ) * (s : ℝ) * Real.logb 2 s ≤
      ((k + 1 - s : ℕ) : ℝ) * Real.logb 2 q)
    (hupper : Real.logb 2 q ≤ (2 + δ) * Real.logb 2 s) :
    (18 - ε) * (s : ℝ)^2 * Real.logb 2 s ≤ (q : ℝ) := by
  let x := Real.logb 2 (s : ℝ)
  let y := Real.logb 2 (q : ℝ)
  let d : ℝ := ((k + 1 - s : ℕ) : ℝ)
  change (1 - δ) * (s : ℝ) * x ≤ d * y at hcount
  change y ≤ (2 + δ) * x at hupper
  change (18 - ε) * (s : ℝ)^2 * x ≤ (q : ℝ)
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith only [hs2]
  have hb : (1 : ℝ) < 2 := by norm_num
  have hx1 : 1 ≤ x := by
    simpa only [Real.logb_self_eq_one hb] using
      Real.logb_le_logb_of_le hb (by norm_num : (0 : ℝ) < 2) hs2
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hscaled : (1 - δ) * (s : ℝ) ≤ d * (2 + δ) := by
    apply (mul_le_mul_right hx).mp
    simpa only [mul_assoc] using hcount.trans (mul_le_mul_of_nonneg_left hupper hd0)
  have hfactor : (1 / 2 - δ) * (2 + δ) ≤ 1 - δ := by
    nlinarith only [hδ, sq_nonneg δ]
  have hd : (1 / 2 - δ) * (s : ℝ) ≤ d := by
    apply (mul_le_mul_right (show 0 < 2 + δ by linarith only [hδ])).mp
    calc
      (1 / 2 - δ) * (s : ℝ) * (2 + δ) = (1 / 2 - δ) * (2 + δ) * (s : ℝ) := by ring
      _ ≤ (1 - δ) * (s : ℝ) := mul_le_mul_of_nonneg_right hfactor hs0.le
      _ ≤ d * (2 + δ) := hscaled
  have hdpos : 0 < d :=
    (mul_pos (by linarith only [hδsmall] : 0 < 1 / 2 - δ) hs0).trans_le hd
  have hsle : s ≤ k + 1 := by
    by_contra h
    have hz : k + 1 - s = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
    simp only [d, hz, Nat.cast_zero, lt_irrefl] at hdpos
  have hdeq : d = (k : ℝ) + 1 - s := by
    simp only [d, Nat.cast_sub hsle, Nat.cast_add, Nat.cast_one]
  rw [hdeq] at hd
  have hk : (3 / 2 - 2 * δ) * (s : ℝ) ≤ k := by
    linarith only [hd, hsδ]
  have hsk : (s : ℝ) ≤ k := by
    have hfactor : (1 : ℝ) ≤ 3 / 2 - 2 * δ := by linarith only [hδsmall]
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hfactor hs0.le).trans hk
  have hy1 : (1 : ℝ) ≤ y :=
    hx1.trans (Real.logb_le_logb_of_le hb hs0 (by exact_mod_cast hsq))
  have hj : 4 * (k : ℝ)^2 * y < (q : ℝ) := (johnson_test (hs.trans hsq)).mp hcap
  have hsq2 : (s : ℝ)^2 ≤ (q : ℝ) := by
    calc
      (s : ℝ)^2 ≤ 4 * (s : ℝ)^2 * 1 := by nlinarith only [sq_nonneg (s : ℝ)]
      _ ≤ 4 * (k : ℝ)^2 * y := by gcongr
      _ ≤ (q : ℝ) := hj.le
  have hxy : 2 * x ≤ y := by
    have hlog := Real.logb_le_logb_of_le hb (pow_pos hs0 2) hsq2
    simpa only [Real.logb_pow hs0, Nat.cast_ofNat] using hlog
  have hmain : 8 * (3 / 2 - 2 * δ)^2 * (s : ℝ)^2 * x ≤ (q : ℝ) := by
    calc
      8 * (3 / 2 - 2 * δ)^2 * (s : ℝ)^2 * x =
          4 * ((3 / 2 - 2 * δ) * (s : ℝ))^2 * (2 * x) := by ring
      _ ≤ 4 * (k : ℝ)^2 * y := by
        have hprod : 0 ≤ (3 / 2 - 2 * δ) * (s : ℝ) :=
          mul_nonneg (by linarith only [hδsmall]) hs0.le
        gcongr
      _ ≤ (q : ℝ) := hj.le
  have hcoef : 18 - ε ≤ 8 * (3 / 2 - 2 * δ)^2 := by
    nlinarith only [hδε, sq_nonneg δ]
  calc
    (18 - ε) * (s : ℝ)^2 * x ≤ 8 * (3 / 2 - 2 * δ)^2 * (s : ℝ)^2 * x :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)) hx.le
    _ ≤ (q : ℝ) := hmain

theorem eighteen_gap (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {s k q : ℕ}, N ≤ s → s ≤ q →
      k ≤ DG285.Plane.johnson q →
      (1 - δ) * (s : ℝ) * Real.logb 2 s ≤ ((k + 1 - s : ℕ) : ℝ) * Real.logb 2 q →
      (18 - ε) * (s : ℝ)^2 * Real.logb 2 s ≤ (q : ℝ) := by
  let δ := min (1 / 8 : ℝ) (ε / 48)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith only [he])
  have hδsmall : δ ≤ 1 / 8 := min_le_left _ _
  have hδε : δ ≤ ε / 48 := min_le_right _ _
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  obtain ⟨L, hL⟩ := log_upper_eventually δ hδ
  refine ⟨δ, hδ, max (max 2 M) L, ?_⟩
  intro s k q hNs hsq hcap hcount
  have hs : 2 ≤ s := (le_max_left 2 M).trans ((le_max_left (max 2 M) L).trans hNs)
  have hMs : M ≤ s := (le_max_right 2 M).trans ((le_max_left (max 2 M) L).trans hNs)
  have hsM : (M : ℝ) ≤ s := by exact_mod_cast hMs
  have hsδ : 1 ≤ δ * (s : ℝ) := by
    have hInv := (div_lt_iff hδ).mp (hM.trans_le hsM)
    linarith only [hInv]
  by_cases hq : 18 * (s : ℝ)^2 * Real.logb 2 s ≤ (q : ℝ)
  · have hs' : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
    have hlog : 0 ≤ Real.logb 2 s := (Real.logb_pos (by norm_num) hs').le
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [he]) (sq_nonneg (s : ℝ))) hlog).trans hq
  · have hq1 : 1 ≤ q := (by decide : 1 ≤ 2).trans (hs.trans hsq)
    exact eighteen_gap_of_bounds hδ hδsmall (by linarith only [hδε])
      hs hsδ hsq hcap hcount (hL ((le_max_right _ _).trans hNs) hq1 (le_of_not_ge hq))

end Andreev.Cost

#print axioms Andreev.Cost.eighteen_gap_of_bounds
#print axioms Andreev.Cost.eighteen_gap
