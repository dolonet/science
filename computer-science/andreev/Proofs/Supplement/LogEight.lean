import CostJohnson

namespace Andreev.Cost

theorem eight_gap_of_bounds {ε δ : ℝ} {s k q : ℕ}
    (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 8) (hδε : 32 * δ ≤ ε)
    (hs : 4 ≤ s) (hsδ : 1 ≤ δ * (s : ℝ)) (hsq : s ≤ q)
    (hcap : k ≤ DG285.Plane.johnson q)
    (hcount : (1 - δ) * (s : ℝ) * Real.logb 2 s ≤ (k : ℝ) + 1) :
    (8 - ε) * (s : ℝ)^2 * (Real.logb 2 s)^3 ≤ (q : ℝ) := by
  have hs4 : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : 0 < (s : ℝ) := by linarith
  have hq2 : 2 ≤ q := by omega
  have hb : (1 : ℝ) < 2 := by norm_num
  let x := Real.logb 2 (s : ℝ)
  let y := Real.logb 2 (q : ℝ)
  change (1 - δ) * (s : ℝ) * x ≤ (k : ℝ) + 1 at hcount
  change (8 - ε) * (s : ℝ)^2 * x^3 ≤ (q : ℝ)
  have hx2 : 2 ≤ x := by
    have hlog := Real.logb_le_logb_of_le hb (by norm_num : (0 : ℝ) < 4) hs4
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.logb_pow (by norm_num : (0 : ℝ) < 2),
      Real.logb_self_eq_one hb] at hlog
    simpa using hlog
  have hx0 : 0 ≤ x := by linarith
  have hloss : 1 ≤ δ * (s : ℝ) * x := by
    have hx1 : 1 ≤ x := by linarith
    have h := mul_le_mul hsδ hx1 (by norm_num : (0 : ℝ) ≤ 1)
      (mul_nonneg hδ.le hs0.le)
    simpa using h
  have hk : (1 - 2 * δ) * (s : ℝ) * x ≤ (k : ℝ) := by
    linarith only [hcount, hloss]
  have hA : (1 / 2 : ℝ) ≤ 1 - 2 * δ := by linarith only [hδsmall]
  have hAs : (s : ℝ) ≤ (1 - 2 * δ) * (s : ℝ) * x := by
    calc
      (s : ℝ) = (1 / 2 : ℝ) * (s : ℝ) * 2 := by ring
      _ ≤ (1 - 2 * δ) * (s : ℝ) * x := by gcongr
  have hsk := hAs.trans hk
  have hxqy : x ≤ y := Real.logb_le_logb_of_le hb hs0 (by exact_mod_cast hsq)
  have hj : 4 * (k : ℝ)^2 * y < (q : ℝ) := (johnson_test hq2).mp hcap
  have hsq2 : (s : ℝ)^2 ≤ (q : ℝ) := by
    have hy1 : (1 : ℝ) ≤ y := by linarith only [hx2, hxqy]
    calc
      (s : ℝ)^2 ≤ 4 * (k : ℝ)^2 * y := by
        calc
          (s : ℝ)^2 ≤ 4 * (s : ℝ)^2 * 1 := by
            nlinarith only [sq_nonneg (s : ℝ)]
          _ ≤ 4 * (k : ℝ)^2 * y := by gcongr
      _ ≤ (q : ℝ) := hj.le
  have hxy : 2 * x ≤ y := by
    have hlog := Real.logb_le_logb_of_le hb (pow_pos hs0 2) hsq2
    simpa only [Real.logb_pow hs0, Nat.cast_ofNat] using hlog
  have hmain : 8 * (1 - 2 * δ)^2 * (s : ℝ)^2 * x^3 ≤ (q : ℝ) := by
    calc
      8 * (1 - 2 * δ)^2 * (s : ℝ)^2 * x^3 =
          4 * ((1 - 2 * δ) * (s : ℝ) * x)^2 * (2 * x) := by ring
      _ ≤ 4 * (k : ℝ)^2 * y := by gcongr
      _ ≤ (q : ℝ) := hj.le
  have hcoef : 8 - ε ≤ 8 * (1 - 2 * δ)^2 := by
    nlinarith only [hδε, sq_nonneg δ]
  calc
    (8 - ε) * (s : ℝ)^2 * x^3 ≤ 8 * (1 - 2 * δ)^2 * (s : ℝ)^2 * x^3 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)) (pow_nonneg hx0 _)
    _ ≤ (q : ℝ) := hmain

theorem eight_gap (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {s k q : ℕ}, N ≤ s → s ≤ q →
      k ≤ DG285.Plane.johnson q →
      (1 - δ) * (s : ℝ) * Real.logb 2 s ≤ (k : ℝ) + 1 →
      (8 - ε) * (s : ℝ)^2 * (Real.logb 2 s)^3 ≤ (q : ℝ) := by
  let δ := min (1 / 8 : ℝ) (ε / 32)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδsmall : δ ≤ 1 / 8 := min_le_left _ _
  have hδε : δ ≤ ε / 32 := min_le_right _ _
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  refine ⟨δ, hδ, max 4 M, ?_⟩
  intro s k q hNs hsq hcap hcount
  have hs : 4 ≤ s := (le_max_left _ _).trans hNs
  have hMs : M ≤ s := (le_max_right _ _).trans hNs
  have hsM : (M : ℝ) ≤ s := by exact_mod_cast hMs
  have hsδ : 1 ≤ δ * (s : ℝ) := by
    have hInv := (div_lt_iff hδ).mp (hM.trans_le hsM)
    linarith only [hInv]
  exact eight_gap_of_bounds hδ hδsmall (by linarith only [hδε]) hs hsδ hsq hcap hcount

#print axioms Andreev.Cost.eight_gap_of_bounds
#print axioms Andreev.Cost.eight_gap
end Andreev.Cost
