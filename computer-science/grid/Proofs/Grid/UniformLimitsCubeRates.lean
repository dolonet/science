import Grid.UniformLimitsCubeCount

/-! The three masses on binary cubes, including the term below the
dominant contribution of the one-cell templates. -/
namespace Grid.Cube
open Finset Estimates

theorem scale_cube_faces (d : ℕ) {z : ℚ} (hz : 0 ≤ z) (hz₁ : z ≤ beta) :
    (d+1:ℚ)^2*z^exponent 2 (width d) ≤ 260^2*spanRate^(width d/4)*z^width d := by
  let t := width d
  let m := t/4
  have ht : (d+1:ℚ) ≤ t := by exact_mod_cast width_le d
  have he : t+2*m ≤ exponent 2 t := by
    have := (exponent_range (t:=t) (by decide : 2 ≤ 2)).1
    dsimp [m]
    omega
  have hz₂ : z^2 ≤ (3/4:ℚ)^2 :=
    pow_le_pow_left hz (hz₁.trans (by norm_num [beta])) _
  have hp := width_poly_rate 2 (by decide) t (pow_nonneg hz _) hz₂
  calc
    _ ≤ (t:ℚ)^2*z^(t+2*m) :=
      mul_le_mul (pow_le_pow_left (by positivity) ht _)
        (pow_le_pow_of_le_one hz (hz₁.trans betaLt.le) he) (pow_nonneg hz _) (by positivity)
    _ = ((t:ℚ)^2*(z^2)^m)*z^t := by rw [pow_add,pow_mul z 2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (pow_nonneg hz _)

theorem rho_width_le_rate (d : ℕ) : rho (width d) ≤ spanRate^(width d/4) :=
  (pow_le_pow_of_le_one betaPos.le betaLt.le
    (show width d/4 ≤ width d by omega)).trans
    (pow_le_pow_left betaPos.le (by norm_num [beta,spanRate]) _)

private theorem mu_width_le_rate (d : ℕ) : mu (width d) ≤ spanRate^(width d/4) :=
  (pow_le_pow_left (by norm_num : (0:ℚ) ≤ 1/3) (by norm_num [beta]) _).trans (rho_width_le_rate d)

theorem cube_subleading_bound (d : ℕ) (hd : 1 ≤ d) :
    |many d-main d-faceMain d| ≤ 356724*spanRate^(width d/4)*faceMain d := by
  let t := width d
  let R := spanRate^(t/4)
  let S := faceMain d
  let A := ∑ i, single (side d) i
  let E := ∑ h ∈ (nonsimpleBoxes (side d)).erase 1, partialTerm (side d) h
  have hN : 2 ≤ ((side d) 0).toNat := by change 2 ≤ 2; decide
  obtain ⟨hl,hu⟩ := shortening_sum (f:=area (side d)) (single:=single (side d))
    (by norm_num : (0:ℚ) ≤ 1/3) (by norm_num) (remove (positive d) 0 (fun _ => le_rfl) hN)
  change 0 ≤ S-A at hl
  change S-A ≤ 2*((d+1:ℕ):ℚ)^2*mu (exponent 2 (area (side d) 0)) at hu
  push_cast at hu
  rw [area_eq] at hu
  obtain ⟨hlo,hup⟩ := (lower_events (positive d) 0 (fun _ => le_rfl) hN).bounds
    (by norm_num) (by norm_num)
  change 0 ≤ S-(1-(c d).a) at hlo
  change S-(1-(c d).a) ≤ ((d+1:ℕ):ℚ)^2*mu (exponent 2 (area (side d) 0)) at hup
  push_cast at hup
  rw [area_eq] at hup
  have hm := scale_cube_faces d (by norm_num : (0:ℚ) ≤ 1/3) (by norm_num [beta])
  change (d+1:ℚ)^2*mu (exponent 2 t) ≤ 260^2*R*mu t at hm
  obtain ⟨he₀,he₁⟩ := cube_middle_mass d
  change 0 ≤ E at he₀
  change E ≤ 18720*R*mu t at he₁
  have hu₀ : 0 ≤ mu (2*t) := by unfold mu; positivity
  have hu₁ : mu (2*t) ≤ R*mu t := by
    unfold mu
    rw [two_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (mu_width_le_rate d) (by positivity)
  have he : diff d = 2*A+main d-4*mu (2*t)+E := by
    rw [separate_cube_partial hd]
    have hunit : partialTerm (side d) 1 = main d-4*mu (2*t) := by
      rw [partialTerm,unit_H,unit_places,size,Nat.cast_ofNat,unit_formula]
      rfl
    rw [hunit]
    change 2*A+(main d-4*mu (2*t))+E = _
    ring
  have he' : many d = diff d-(1-(c d).a)+mu (2*t) := by unfold many diff; ring
  have hS : mu t ≤ S := by
    change mu t ≤ faceMain d
    rw [faceMain_eq]
    exact le_mul_of_one_le_left (by unfold mu; positivity)
      (by linarith only [Nat.cast_nonneg (α:=ℚ) d])
  have hR : 0 ≤ R*mu t := by
    exact mul_nonneg (pow_nonneg spanRate_pos.le _) (by unfold mu; positivity)
  refine le_trans (?_ : |many d-main d-S| ≤ 356724*R*mu t) ?_
  · rw [he',he,abs_le]
    constructor <;> linarith only [hl,hu,hlo,hup,hm,he₀,he₁,hu₀,hu₁,hR]
  · exact mul_le_mul_of_nonneg_left hS (mul_nonneg (by norm_num) (pow_nonneg spanRate_pos.le _))

theorem cube_numerator_bound (d : ℕ) :
    |num d-faceMain d| ≤ 520*spanRate^(width d/4)*faceMain d := by
  let t := width d
  let R := spanRate^(t/4)
  let S := faceMain d
  let n := side d
  let r := (screen n).erase n
  let s := univ.image (shorten n)
  let f := fun h : Fin (d+1) → ℤ => (spanningBlack h:ℚ)/3^volume n
  have hS : mu t ≤ S := by
    change mu t ≤ faceMain d
    rw [faceMain_eq]
    exact le_mul_of_one_le_left (by unfold mu; positivity)
      (by linarith only [Nat.cast_nonneg (α:=ℚ) d])
  have hSp : 0 ≤ S := (faceMain_pos d).le
  have hs : s ⊆ r := by
    intro h hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    refine mem_erase.mpr ⟨?_,(shorten_mem (positive d) i).mpr (by change (1:ℤ)<2; decide)⟩
    intro he
    have := congrFun he i
    rw [shorten_same] at this
    change (2:ℤ)-1=2 at this
    omega
  have he : num d = ∑ h ∈ r, f h := by
    unfold num c gx
    change ((good (screen n)).card:ℚ)/3^volume n-((spanningBlack n:ℕ):ℚ)/3^volume n = _
    rw [theorem10_good,← add_sum_erase _ _ (full d),Nat.cast_add,add_div,add_sub_cancel_left,
      Nat.cast_sum,sum_div]
  have hsingle : (∑ h ∈ s, f h) ≤ S := by
    dsimp only [s]
    rw [sum_image (fun _ _ _ _ h => shorten_injective n h)]
    dsimp only [S,faceMain,faceSum]
    apply sum_le_sum
    intro i _
    have hv : volume (shorten n i) = t := by
      have hh := shorten_volume (positive d) i
      change volume (shorten (side d) i)+area (side d) i=volume (side d) at hh
      rw [area_eq,size] at hh
      exact Nat.add_right_cancel (hh.trans (two_mul t))
    refine (div_le_div_of_nonneg_right (show (spanningBlack (shorten n i):ℚ) ≤ 3^volume (shorten n i) by
      exact_mod_cast spanning_le (shorten n i)) (by positivity)).trans_eq ?_
    rw [Longitudinal.power_ratio 3 (by norm_num)
      (Longitudinal.volume_le ((shorten_mem (positive d) i).mpr (show (1:ℤ)<2 by decide))),
      hv, show volume n = 2*t from size d,area_eq]
    congr 1
    omega
  have ht₁ : ∀ h ∈ nonsimpleBoxes n, f h ≤ mu t*(1/9:ℚ)^(t/4) := by
    intro h hh
    have hh' : h ∈ screen n := (mem_erase.mp (mem_sdiff.mp hh).1).2
    have hv := nonsimple_volume hh
    have heq : t+2*(t/4) ≤ volume n-volume h := by
      change volume h ≤ t/2 at hv
      rw [show volume n = 2*t from size d]
      omega
    refine (div_le_div_of_nonneg_right (show (spanningBlack h:ℚ) ≤ 3^volume h by
      exact_mod_cast spanning_le h) (by positivity)).trans ?_
    rw [Longitudinal.power_ratio 3 (by norm_num) (Longitudinal.volume_le hh')]
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) heq).trans_eq ?_
    rw [pow_add,pow_mul (1/3:ℚ) 2]
    norm_num [mu]
  have hrest : (∑ h ∈ nonsimpleBoxes n, f h) ≤ 520*R*mu t := by
    have hc : ((nonsimpleBoxes n).card:ℚ) ≤ 2*(t:ℚ) := by
      have h := card_le_card (s:=nonsimpleBoxes n) (t:=screen n)
        (fun _ hh => (mem_erase.mp (mem_sdiff.mp hh).1).2)
      rw [screen_card,show volume n=2*t from size d] at h
      exact_mod_cast h
    calc
      _ ≤ ((nonsimpleBoxes n).card:ℚ)*(mu t*(1/9:ℚ)^(t/4)) := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ ht₁
      _ ≤ (2*(t:ℚ))*(mu t*(1/9:ℚ)^(t/4)) := mul_le_mul_of_nonneg_right hc (by unfold mu; positivity)
      _ = 2*((t:ℚ)^1*(1/9:ℚ)^(t/4))*mu t := by ring
      _ ≤ _ := by
        have h := width_poly_rate 1 (by decide) t (by norm_num : (0:ℚ) ≤ 1/9) (by norm_num)
        dsimp only [R]
        nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ mu t by unfold mu; positivity)]
  have hlo := sample_lower (positive d) 0 (fun _ => le_rfl)
  have hz : unitSum n = 0 := by
    apply sum_eq_zero
    intro i hi
    exact False.elim ((mem_filter.mp hi).2 (show (1:ℤ)<2 by decide))
  rw [show side d = n from rfl, hz, sub_zero, show area n 0 = t from area_eq _ _] at hlo
  push_cast at hlo
  change (1-2*(d+1:ℚ)*rho (t/2))*S ≤ num d at hlo
  have hrho : rho (t/2) ≤ (4/9:ℚ)^(t/4) := by
    apply le_trans (pow_le_pow_of_le_one betaPos.le betaLt.le (show 2*(t/4) ≤ t/2 by omega))
    rw [pow_mul]
    norm_num [beta]
  have hd : (d+1:ℚ) ≤ t := by exact_mod_cast width_le d
  have hD : 2*(d+1:ℚ)*rho (t/2) ≤ 520*R := calc
    _ ≤ (2*(t:ℚ))*(4/9:ℚ)^(t/4) :=
      mul_le_mul (by linarith only [hd]) hrho (pow_nonneg betaPos.le _) (by positivity)
    _ = 2*((t:ℚ)^1*(4/9:ℚ)^(t/4)) := by ring
    _ ≤ _ := by
      have hh := width_poly_rate 1 (by decide) t (by norm_num : (0:ℚ) ≤ 4/9) (by norm_num)
      dsimp only [R]
      linarith only [hh]
  rw [← sum_sdiff (f:=f) hs] at he
  change num d = (∑ h ∈ nonsimpleBoxes n, f h) + _ at he
  change |num d-S| ≤ 520*R*S
  rw [abs_le]
  have hS' := mul_le_mul_of_nonneg_left hS
    (show 0 ≤ 520*R from mul_nonneg (by norm_num) (pow_nonneg spanRate_pos.le _))
  exact ⟨by linarith only [hlo,mul_le_mul_of_nonneg_right hD hSp],
    by linarith only [he,hsingle,hrest,hS']⟩

end Grid.Cube
