import LogMargin
import CostJohnson

namespace Andreev.Direct

theorem tour_power {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      2^47 * (M : ℝ)^2 * (Real.logb 2 M)^5 ≤ (M : ℝ)^(2+ε : ℝ) := by
  let r := ε / 4
  have hr : 0 < r := by dsimp [r]; linarith
  obtain ⟨N, hN⟩ := Andreev.Network.log_margin (r := ε / 12) (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_gt ((2^47 : ℝ) ^ r⁻¹)
  refine ⟨max 2 (max N K), ?_⟩
  intro M hM
  have hM2 : (2 : ℝ) ≤ M := by
    exact_mod_cast (le_trans (le_max_left 2 (max N K)) hM)
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by norm_num) hM2
  have hMK : (K : ℝ) ≤ M := by
    exact_mod_cast (le_trans ((le_max_right N K).trans (le_max_right 2 (max N K))) hM)
  have hMpow : (2^47 : ℝ) ≤ (M : ℝ)^r := by
    calc
      (2^47 : ℝ) = ((2^47 : ℝ)^r⁻¹)^r :=
        (Real.rpow_inv_rpow (by positivity) hr.ne').symm
      _ ≤ (M : ℝ)^r :=
        Real.rpow_le_rpow (by positivity) (hK.le.trans hMK) hr.le
  have hlog : 1 ≤ Real.logb 2 M := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hM2
  have hmargin := hN M ((le_max_left N K).trans ((le_max_right 2 (max N K)).trans hM))
  rw [show 3 * (ε / 12) = r by dsimp [r]; ring] at hmargin
  have hlogSq : (Real.logb 2 M)^2 ≤ (M : ℝ)^r := by
    linarith [sq_nonneg (Real.logb 2 M)]
  have hlogSix : (Real.logb 2 M)^6 ≤ ((M : ℝ)^r)^3 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul]
    exact pow_le_pow_left (sq_nonneg (Real.logb 2 M)) hlogSq 3
  have hlogFive : (Real.logb 2 M)^5 ≤ ((M : ℝ)^r)^3 :=
    (pow_le_pow_right hlog (by decide : 5 ≤ 6)).trans hlogSix
  have hpow : ((M : ℝ)^r)^4 = (M : ℝ)^ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
    congr 1
    dsimp [r]
    norm_num
  calc
    2^47 * (M : ℝ)^2 * (Real.logb 2 M)^5 =
        (M : ℝ)^2 * ((2^47 : ℝ) * (Real.logb 2 M)^5) := by ring
    _ ≤ (M : ℝ)^2 * ((M : ℝ)^r * ((M : ℝ)^r)^3) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hMpow hlogFive (by positivity) (by positivity)) (sq_nonneg _)
    _ = (M : ℝ)^2 * ((M : ℝ)^r)^4 := by ring
    _ = (M : ℝ)^(2+ε : ℝ) := by rw [hpow, Real.rpow_add hMpos, Real.rpow_two]

end Andreev.Direct

#print axioms Andreev.Direct.tour_power
