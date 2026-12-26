import Grid.UniformLimitsRates

/-! Quantitative leading coefficients when the longest side is at least
three. The bounds depend on cross-section alone after normalization by
the appropriate face sum. -/
namespace Grid.Estimates
open Finset
variable {d : ℕ} {n : Fin d → ℤ}

private theorem cast_dim_le (hn : ∀ i, 2 ≤ n i) (l : Fin d) : (d:ℚ) ≤ 2*(area n l:ℚ) := by
  exact_mod_cast (show d ≤ 2*area n l from
    (Nat.le_succ d).trans ((twoPow d).trans (dimension_le_width hn l)))

private theorem rate_le_one (t : ℕ) : spanRate^(t/4) ≤ 1 :=
  pow_le_one _ spanRate_pos.le spanRate_lt.le

private theorem scale_exponent {N : ℕ} (hN : 2 ≤ N) (t : ℕ) {z : ℚ}
    (hz : 0 ≤ z) (hz₁ : z ≤ 1) :
    z^exponent N t ≤ z^t * (z^2)^(t/4) := by
  have he : t+2*(t/4) ≤ exponent N t := by have hl := (exponent_range (t:=t) hN).1; omega
  calc
    _ ≤ z^(t+2*(t/4)) := pow_le_pow_of_le_one hz hz₁ he
    _ = _ := by rw [pow_add,pow_mul z 2]

private theorem scale_mu_count {N : ℕ} (hN : 2 ≤ N) (t : ℕ) :
    mu (N*t) ≤ mu t * (1/9:ℚ)^(t/4) := by
  exact (mu_volume hN t).trans
    (by simpa only [mu, show (1/3:ℚ)^2 = 1/9 by norm_num] using
      scale_exponent hN t (by norm_num : (0:ℚ) ≤ 1/3) (by norm_num))

theorem face_sum_at_axis (l : Fin d) {z : ℚ} (hz : 0 ≤ z) :
    z^area n l ≤ faceSum (area n) z :=
  single_le_sum (f:=fun i => z^area n i) (fun _ _ => pow_nonneg hz _) (mem_univ l)

theorem white_mass_small (l : Fin d) (hN : 3 ≤ (n l).toNat) :
    rho (volume n) ≤ spanRate^(area n l/4)*mu (area n l) := by
  let t := area n l
  have hn : 3*t ≤ volume n := by
    rw [← area_volume n l]
    exact Nat.mul_le_mul_right _ hN
  calc
    _ ≤ beta^(3*t) := pow_le_pow_of_le_one betaPos.le betaLt.le hn
    _ = (8/9:ℚ)^t*mu t := by
      rw [mu,pow_mul,← mul_pow]
      norm_num [beta]
    _ ≤ spanRate^(t/4)*mu t := by
      apply mul_le_mul_of_nonneg_right _ (by unfold mu; positivity)
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show t/4 ≤ t by omega)).trans
        (pow_le_pow_left (by norm_num) (by norm_num [spanRate]) _)

def tallCountK : ℚ := 520 + (2:ℚ)^64*8*260^3 + 108

theorem tallCountK_pos : 0 < tallCountK := by norm_num [tallCountK]

theorem tall_count_relative (hn : ∀ i, 2 ≤ n i) (l : Fin d)
    (hl : ∀ i, n i ≤ n l) (hN : 3 ≤ (n l).toNat) :
    let t := area n l
    let S := faceSum (area n) (1/3)
    |(counts n).r-1+mu (volume n)-S| ≤ tallCountK*spanRate^(t/4)*S := by
  let t := area n l
  let e := exponent (n l).toNat t
  let R := spanRate^(t/4)
  have hN₂ : 2 ≤ (n l).toNat := by omega
  have ht := cast_dim_le hn l
  have hμ : mu (volume n) ≤ mu t * (1/9:ℚ)^(t/4) := by
    rw [← area_volume n l]
    exact scale_mu_count hN₂ t
  have hμe : mu e ≤ mu t * (1/9:ℚ)^(t/4) := by
    simpa only [mu, show (1/3:ℚ)^2 = 1/9 by norm_num] using
      scale_exponent hN₂ t (by norm_num : (0:ℚ) ≤ 1/3) (by norm_num)
  have h1 : (d:ℚ)*mu (volume n) ≤ 520*R*mu t := by
    calc
      _ ≤ (2*(t:ℚ))*(mu t*(1/9:ℚ)^(t/4)) :=
        mul_le_mul ht hμ (by unfold mu; positivity) (by positivity)
      _ = 2*((t:ℚ)^1*(1/9:ℚ)^(t/4))*mu t := by ring
      _ ≤ _ := by
        have h := width_poly_rate 1 (by decide) t (by norm_num : (0:ℚ) ≤ 1/9) (by norm_num)
        dsimp only [R]
        nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ mu t by unfold mu; positivity)]
  have h2 : ((2:ℚ)^64*(2*(t:ℚ))^3)*mu e ≤ ((2:ℚ)^64*8*260^3)*R*mu t := by
    have h := width_poly_rate 3 (by decide) t (by norm_num : (0:ℚ) ≤ 1/9) (by norm_num)
    calc
      _ ≤ ((2:ℚ)^64*(2*(t:ℚ))^3)*(mu t*(1/9:ℚ)^(t/4)) :=
        mul_le_mul_of_nonneg_left hμe (by positivity)
      _ = ((2:ℚ)^64*8)*((t:ℚ)^3*(1/9:ℚ)^(t/4))*mu t := by ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h (show (0:ℚ) ≤ 2^64*8 by positivity))
          (show 0 ≤ mu t by unfold mu; positivity)
        simpa only [R,mul_assoc] using hh
  have h3 : 4*beta^((11*t+3)/4) ≤ 108*R*mu t := high_span_rate t
  have hS : mu t ≤ faceSum (area n) (1/3) := face_sum_at_axis l (by norm_num)
  refine (tall_count_error hn l hl hN).trans (?_ : _ ≤ tallCountK*R*faceSum (area n) (1/3))
  apply le_trans _ (mul_le_mul_of_nonneg_left hS (mul_nonneg tallCountK_pos.le (pow_nonneg spanRate_pos.le _)))
  change (d:ℚ)*mu (volume n) + ((2:ℚ)^64*(2*(t:ℚ))^3)*mu e + 4*beta^((11*t+3)/4) ≤ _
  unfold tallCountK
  linarith only [h1,h2,h3]

theorem tall_numerator_relative (hn : ∀ i, 2 ≤ n i) (l : Fin d)
    (hl : ∀ i, n i ≤ n l) (hN : 3 ≤ (n l).toNat) :
    let t := area n l
    let S := faceSum (area n) (1/3)
    |(counts n).g-gx n-S| ≤ (tallCountK+1040)*spanRate^(t/4)*S := by
  let t := area n l
  let S := faceSum (area n) (1/3)
  let R := spanRate^(t/4)
  have hS : 0 ≤ S := (pow_nonneg (by norm_num : (0:ℚ) ≤ 1/3) t).trans
    (face_sum_at_axis l (by norm_num))
  have hR : 0 ≤ R := pow_nonneg spanRate_pos.le _
  have hn' : ∀ i, 1 ≤ n i := fun i => (by decide : (1:ℤ) ≤ 2).trans (hn i)
  have hu : unitSum n = 0 := by
    unfold unitSum
    apply sum_eq_zero
    intro i hi
    exact False.elim ((mem_filter.mp hi).2 (by have := hn i; omega))
  have hlo := sample_lower hn' l hl
  rw [hu,sub_zero] at hlo
  change (1-2*d*rho (t/2))*S ≤ (counts n).g-gx n at hlo
  have hhi := sample_upper_normalized hn' l
  rw [show (n l).toNat * area n l = volume n from area_volume n l] at hhi
  change (counts n).g-gx n ≤ (counts n).r-1+mu (volume n) at hhi
  have hA := (abs_le.mp (tall_count_relative hn l hl hN)).2
  change (counts n).r-1+mu (volume n)-S ≤ tallCountK*R*S at hA
  have hrho : rho (t/2) ≤ (4/9:ℚ)^(t/4) := by
    apply le_trans (pow_le_pow_of_le_one betaPos.le betaLt.le (show 2*(t/4) ≤ t/2 by omega))
    rw [pow_mul]
    norm_num [beta]
  have hD : 2*(d:ℚ)*rho (t/2) ≤ 1040*R := calc
    _ ≤ (4*(t:ℚ))*(4/9:ℚ)^(t/4) :=
      mul_le_mul (by linarith only [cast_dim_le hn l]) hrho (pow_nonneg betaPos.le _) (by positivity)
    _ = 4*((t:ℚ)^1*(4/9:ℚ)^(t/4)) := by ring
    _ ≤ _ := by
      have hh := width_poly_rate 1 (by decide) t (by norm_num : (0:ℚ) ≤ 4/9) (by norm_num)
      dsimp only [R]
      linarith only [hh]
  change |(counts n).g-gx n-S| ≤ (tallCountK+1040)*R*S
  rw [abs_le]
  exact ⟨by linarith only [hlo,mul_le_mul_of_nonneg_right hD hS,
      mul_nonneg (mul_nonneg tallCountK_pos.le hR) hS],
    by linarith only [hhi,hA,mul_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 1040) hR) hS]⟩

def tallMovableK : ℚ := 16*260^2 + tallCountK + 3

theorem tallMovableK_pos : 0 < tallMovableK := by norm_num [tallMovableK,tallCountK]

theorem tall_movable_relative (hn : ∀ i, 2 ≤ n i) (l : Fin d)
    (hl : ∀ i, n i ≤ n l) (hN : 3 ≤ (n l).toNat) :
    let t := area n l
    let B := faceSum (area n) beta
    |(counts n).r-gx n-mu (volume n)-2*B| ≤ tallMovableK*spanRate^(t/4)*(2*B) := by
  let t := area n l
  let e := exponent (n l).toNat t
  let B := faceSum (area n) beta
  let S := faceSum (area n) (1/3)
  let R := spanRate^(t/4)
  have hn' : ∀ i, 1 ≤ n i := fun i => (by decide : (1:ℤ) ≤ 2).trans (hn i)
  have hN₂ : 2 ≤ (n l).toNat := by omega
  have ht := cast_dim_le hn l
  have hB : rho t ≤ B := face_sum_at_axis l betaPos.le
  have hBp : 0 ≤ B := (pow_nonneg betaPos.le _).trans hB
  have hR : 0 ≤ R := pow_nonneg spanRate_pos.le _
  have hS : 0 ≤ S := (pow_nonneg (by norm_num : (0:ℚ) ≤ 1/3) t).trans
    (face_sum_at_axis l (by norm_num))
  have hLam : lam t ≤ R := by
    exact (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num)
      (show t/4 ≤ t by omega)).trans (pow_le_pow_left (by norm_num) (by norm_num [spanRate]) _)
  have hSB : S ≤ R*B := (compare_faces (fun i => area_le hn' (hl i))).trans
    (mul_le_mul_of_nonneg_right hLam hBp)
  have hSB' : S ≤ B := hSB.trans (mul_le_of_le_one_left hBp (rate_le_one t))
  have hμ : mu (volume n) ≤ R*B := calc
    _ ≤ mu t * (1/9:ℚ)^(t/4) := by rw [← area_volume n l]; exact scale_mu_count hN₂ t
    _ ≤ B*R := mul_le_mul
      ((pow_le_pow_left (by norm_num : (0:ℚ) ≤ 1/3) (by norm_num [beta]) t).trans hB)
      (pow_le_pow_left (by norm_num) (by norm_num [spanRate]) _) (by positivity) hBp
    _ = _ := mul_comm _ _
  have hρe : rho e ≤ rho t * (4/9:ℚ)^(t/4) := by
    simpa only [rho,show beta^2 = (4/9:ℚ) by norm_num [beta]] using
      scale_exponent hN₂ t betaPos.le betaLt.le
  have hm : (2*(d:ℚ))^2*rho e ≤ (16*260^2)*R*B := by
    have hh := width_poly_rate 2 (by decide) t (by norm_num : (0:ℚ) ≤ 4/9) (by norm_num)
    calc
      _ ≤ (4*(t:ℚ))^2*(B*(4/9:ℚ)^(t/4)) :=
        mul_le_mul (pow_le_pow_left (by positivity) (by linarith only [ht]) _)
          (hρe.trans (mul_le_mul_of_nonneg_right hB (by positivity)))
          (pow_nonneg betaPos.le _) (by positivity)
      _ = 16*((t:ℚ)^2*(4/9:ℚ)^(t/4))*B := by ring
      _ ≤ _ := by
        simpa only [R,mul_assoc] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℚ) ≤ 16)) hBp
  obtain ⟨hb0,hb1⟩ := (black_events hn' l hl hN₂).bounds betaPos.le betaLt.le
  push_cast at hb1
  change 0 ≤ 2*B-(1-gx n) at hb0
  change 2*B-(1-gx n) ≤ (2*(d:ℚ))^2*rho e at hb1
  have hB' := hb1.trans hm
  have hA := (tall_count_relative hn l hl hN).trans
    (mul_le_mul_of_nonneg_left hSB' (mul_nonneg tallCountK_pos.le hR))
  have hμ0 : 0 ≤ mu (volume n) := by unfold mu; positivity
  have hmul := mul_nonneg (mul_nonneg tallMovableK_pos.le hR) hBp
  change |(counts n).r-gx n-mu (volume n)-2*B| ≤ tallMovableK*R*(2*B)
  rw [abs_le]
  obtain ⟨ha0,ha1⟩ := abs_le.mp hA
  unfold tallMovableK at hmul ⊢
  constructor <;> linarith only [hb0,hB',ha0,ha1,hS,hSB,hμ,hμ0,hmul,
    mul_nonneg (by norm_num : (0:ℚ) ≤ 16*260^2+2) (mul_nonneg hR hBp)]

end Grid.Estimates
