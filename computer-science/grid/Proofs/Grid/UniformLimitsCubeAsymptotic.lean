import Grid.UniformLimitsCubeRates
import Grid.UniformLimitsCubeWhiteRate

/-! The three mass statements and conditional probabilities on cubes.
The ambient dimension in this file is d+1, and the half-volume is 2^d. -/
namespace Grid.Cube
open Finset Estimates

noncomputable def movableMass (d : ℕ) :=
  (c d).r-gx (side d)-mu (volume (side d))

def movableMain (d : ℕ) := 2*faceSum (area (side d)) beta

theorem movableMain_eq (d : ℕ) : movableMain d = 2*(d+1:ℚ)*rho (width d) := by
  simp [movableMain,faceSum,area_eq,rho,Finset.sum_const,nsmul_eq_mul,mul_assoc]

theorem movableMain_pos (d : ℕ) : 0 < movableMain d := by
  rw [movableMain_eq]
  exact mul_pos (by positivity) (pow_pos betaPos _)

theorem cube_movable_bound (d : ℕ) :
    |movableMass d-movableMain d| ≤ 275603*spanRate^(width d/4)*movableMain d := by
  let t := width d
  let R := spanRate^(t/4)
  let B := movableMain d
  have hN : 2 ≤ ((side d) 0).toNat := by change 2 ≤ 2; decide
  obtain ⟨hB₁,hB₂⟩ := (black_events (positive d) 0 (fun _ => le_rfl) hN).bounds betaPos.le betaLt.le
  change 0 ≤ B-(1-gx (side d)) at hB₁
  change B-(1-gx (side d)) ≤ ((2*(d+1):ℕ):ℚ)^2*rho (exponent 2 (area (side d) 0)) at hB₂
  rw [area_eq] at hB₂
  push_cast at hB₂
  have hE : B-(1-gx (side d)) ≤ (4*260^2)*R*rho t := calc
    _ ≤ (2*(d+1:ℚ))^2*rho (exponent 2 t) := hB₂
    _ = 4*((d+1:ℚ)^2*rho (exponent 2 t)) := by ring
    _ ≤ _ := by
      have hh := scale_cube_faces d betaPos.le le_rfl
      change ((d+1:ℚ)^2)*rho (exponent 2 t) ≤ 260^2*R*rho t at hh
      linarith only [hh]
  have hL : lam t ≤ (3/4:ℚ)^(t/4) :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num)
      (show t/4 ≤ t by omega)).trans (pow_le_pow_left (by norm_num) (by norm_num) _)
  have heq : mu t = lam t*rho t := by rw [mu,lam,rho,← mul_pow]; norm_num [beta]
  have hother : 20*(t:ℚ)*mu t ≤ 5200*R*rho t := by
    rw [heq]
    calc
      _ ≤ 20*(t:ℚ)*((3/4:ℚ)^(t/4)*rho t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (pow_nonneg betaPos.le _)) (by positivity)
      _ = 20*((t:ℚ)^1*(3/4:ℚ)^(t/4))*rho t := by ring
      _ ≤ (20*(260^1*R))*rho t := by
        have h := width_poly_rate 1 (by decide) t (by norm_num : (0:ℚ) ≤ 3/4) (by norm_num)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h (by norm_num)) (pow_nonneg betaPos.le t)
      _ = _ := by ring
  have ⟨ha₀,ha₁⟩ := abs_le.mp ((common_bound d).2.1.trans hother)
  have hρ : rho (2*t) ≤ R*rho t := by
    unfold rho
    rw [two_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (rho_width_le_rate d) (pow_nonneg betaPos.le _)
  have hμ : mu (2*t) ≤ R*rho t :=
    (pow_le_pow_left (by norm_num : (0:ℚ) ≤ 1/3) (by norm_num [beta]) _).trans hρ
  have hmp : 0 ≤ main d := (main_pos d).le
  have hμp : 0 ≤ mu (2*t) := by unfold mu; positivity
  have hmain : main d ≤ 2*R*rho t := by
    unfold main
    linarith only [hρ]
  have hR : 0 ≤ R*rho t := mul_nonneg (pow_nonneg spanRate_pos.le _) (pow_nonneg betaPos.le _)
  have hm : movableMass d = many d+(1-gx (side d))-2*mu (2*t) := by
    unfold movableMass many
    rw [size]
    ring
  have hsub : rho t ≤ B := by
    change rho t ≤ movableMain d
    rw [movableMain_eq]
    exact le_mul_of_one_le_left (pow_nonneg betaPos.le _)
      (by linarith only [Nat.cast_nonneg (α:=ℚ) d])
  change |movableMass d-B| ≤ 275603*R*B
  apply le_trans _ (mul_le_mul_of_nonneg_left hsub (mul_nonneg (by norm_num) (pow_nonneg spanRate_pos.le _)))
  rw [hm,abs_le]
  constructor <;> linarith only [hB₁,hE,ha₀,ha₁,hmp,hmain,hμ,hμp,hR]

theorem cube_movable_equivalent : Equivalent movableMass movableMain :=
  equivalent_of_span_rate cube_width_growth (by norm_num : (0:ℚ)<275603) movableMain_pos cube_movable_bound

theorem cube_numerator_equivalent : Equivalent num faceMain :=
  equivalent_of_span_rate cube_width_growth (by norm_num : (0:ℚ)<520) faceMain_pos cube_numerator_bound

theorem cube_multiple_subleading :
    Converges (fun d => (many d-main d-faceMain d)/faceMain d) 0 := by
  let f := fun d => (many d-main d-faceMain d)/faceMain d
  have hf : Converges (fun d => if 1 ≤ d then f d else 0) 0 := by
    apply span_rate_limit cube_width_growth (K:=356724) (by norm_num)
    intro d
    by_cases hd : 1 ≤ d
    · rw [if_pos hd]
      dsimp only [f]
      rw [sub_zero,abs_div,abs_of_pos (faceMain_pos d),div_le_iff (faceMain_pos d)]
      exact cube_subleading_bound d hd
    · rw [if_neg hd,sub_zero,abs_zero]
      exact mul_nonneg (by norm_num) (pow_nonneg spanRate_pos.le _)
  intro ε he
  obtain ⟨m,hm⟩ := hf ε he
  refine ⟨max 1 m,fun d hd => ?_⟩
  have hh := hm d (le_trans (le_max_right ..) hd)
  change |(if 1 ≤ d then f d else 0)-0| < ε at hh
  rw [if_pos (le_trans (le_max_left ..) hd)] at hh
  exact hh

private theorem black_numerator_negligible :
    Converges (fun d => num d/rho (volume (side d))) 0 := by
  apply cube_error
  intro d
  have hp : 0 < rho (2*width d) := pow_pos betaPos _
  rw [size,sub_zero,abs_of_nonneg (div_nonneg (numerator d).1 hp.le),div_le_iff hp]
  have h := (numerator d).2
  rw [scale] at h
  change num d ≤ 20*(width d:ℚ)*(3/4:ℚ)^width d*rho (2*width d)
  linarith only [h,show 0 ≤ (width d:ℚ)*(3/4:ℚ)^width d*rho (2*width d) from
    mul_nonneg (by positivity) (pow_nonneg betaPos.le _)]

theorem invariant_cube_numerator :
    Equivalent (fun d => num d+whiteExtra d) (fun d => rho (volume (side d))) := by
  intro ε he
  obtain ⟨m,hm⟩ := black_numerator_negligible (ε/2) (by linarith)
  obtain ⟨k,hk⟩ := whiteExtra_equivalent (ε/2) (by linarith)
  refine ⟨max m k,fun d hd => ?_⟩
  change |(num d+whiteExtra d)/rho (volume (side d))-1| < ε
  rw [add_div,add_sub_assoc]
  have h₁ := hm d (le_trans (le_max_left ..) hd)
  have h₂ := hk d (le_trans (le_max_right ..) hd)
  dsimp only at h₁ h₂
  rw [sub_zero] at h₁
  exact (abs_add _ _).trans_lt (by linarith only [h₁,h₂])

end Grid.Cube
