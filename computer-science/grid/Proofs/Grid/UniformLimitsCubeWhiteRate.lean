import Grid.UniformLimitsCubeWhite
import Grid.CubeLimits

/-! The additional invariant mass is asymptotic to the normalized number
of binary labellings. -/
namespace Grid.Cube
open Finset Estimates

noncomputable def whiteCount (d : ℕ) := (White.invariantWhiteTables (screen (side d))).card

noncomputable def whiteExtra (d : ℕ) : ℚ :=
  (((whiteCount d - 1 : ℕ) : ℚ))/3^volume (side d)

theorem whiteCount_pos (d : ℕ) : 1 ≤ whiteCount d := by
  apply le_trans _ (white_count_face_lower (side d) (positive d))
  have h : (masks (side d)).Nonempty := ⟨_,box_mem (full d)⟩
  simpa only [H,show (2:ℕ)-1=1 by decide,one_pow,sum_const,nsmul_eq_mul,mul_one] using h.card_pos

theorem cube_width_growth : Grows width := by
  exact fun M => ⟨M,fun j hj => hj.trans (Nat.le_of_succ_le (width_le j))⟩

private theorem white_count_loss (d : ℕ) :
    0 ≤ 1 - (whiteCount d:ℚ)/2^volume (side d) ∧
    1 - (whiteCount d:ℚ)/2^volume (side d) ≤ 2*(d+1:ℚ)*lam (width d) := by
  have hc := white_count_bound (screen (side d))
  rw [screen_card] at hc
  change whiteCount d ≤ 2^volume (side d) at hc
  have hu : (whiteCount d:ℚ) ≤ 2^volume (side d) := by exact_mod_cast hc
  refine ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr hu),?_⟩
  have hH := white_count_face_lower (side d) (positive d)
  have he : (H 2 (side d):ℚ)/2^volume (side d) ≤ (whiteCount d:ℚ)/2^volume (side d) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hH) (by positivity)
  have hf : (H 2 (side d):ℚ)/2^volume (side d) = ∑ D ∈ masks (side d),
      Grid.weight (1:ℚ) 1 ((1+1)^volume (side d)) (box (side d)) D := by
    norm_num [H,Grid.weight,← sum_div,Nat.cast_sum,div_eq_mul_inv]
  have hm := (mask_loss (positive d) 0 (a:=1) (b:=1) (by norm_num) (by norm_num) (by norm_num)).2
  rw [hf] at he
  have hsum : (∑ i : Fin (d+1), (1/(1+1):ℚ)^area (side d) i) = (d+1:ℚ)*lam (width d) := by
    norm_num [area_eq,sum_const,nsmul_eq_mul,lam]
  rw [hsum] at hm
  exact (sub_le_sub_left he 1).trans (hm.trans_eq (mul_assoc _ _ _).symm)

theorem whiteExtra_relative (d : ℕ) :
    |whiteExtra d-rho (volume (side d))| ≤ 521*spanRate^(width d/4)*rho (volume (side d)) := by
  let n := volume (side d)
  let t := width d
  let R := spanRate^(t/4)
  have hp : 0 < rho n := pow_pos betaPos _
  have he : whiteExtra d/rho n = ((whiteCount d:ℚ)-1)/2^n := by
    rw [whiteExtra,Nat.cast_sub (whiteCount_pos d),Nat.cast_one]
    change (((whiteCount d:ℚ)-1)/3^n)/rho n = _
    rw [rho,beta,div_pow,div_div_div_cancel_right _ (by positivity)]
  have ⟨h₁,h₂⟩ := white_count_loss d
  have hLam : lam t ≤ (3/4:ℚ)^(t/4) :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num)
      (show t/4 ≤ t by omega)).trans (pow_le_pow_left (by norm_num) (by norm_num) _)
  have hUB : lam n ≤ R := by
    have hnt : t ≤ n := by dsimp [n,t]; rw [size]; omega
    refine (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num) hnt).trans (hLam.trans ?_)
    exact pow_le_pow_left (by norm_num) (by norm_num [spanRate]) _
  have hwidth : (d+1:ℚ) ≤ t := by exact_mod_cast width_le d
  have hR : 0 ≤ R := pow_nonneg spanRate_pos.le _
  have hterm : 2*(d+1:ℚ)*lam t ≤ 520*R := calc
    _ ≤ 2*(t:ℚ)*(3/4:ℚ)^(t/4) :=
      mul_le_mul (by linarith only [hwidth]) hLam (by unfold lam; positivity) (by positivity)
    _ = 2*((t:ℚ)^1*(3/4:ℚ)^(t/4)) := by ring
    _ ≤ _ := by
      have hh := width_poly_rate 1 (by decide) t (by norm_num : (0:ℚ) ≤ 3/4) (by norm_num)
      dsimp only [R]
      linarith only [hh]
  have hr : |whiteExtra d/rho n-1| ≤ 521*R := by
    rw [he,sub_div,abs_le]
    have hn : (1:ℚ)/2^n = lam n := by simp [lam,div_pow]
    rw [hn]
    have hL : 0 ≤ lam n := by unfold lam; positivity
    exact ⟨by linarith only [h₂,hterm,hUB], by linarith only [h₁,hL,hR]⟩
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff hp] at hr
  exact hr

theorem whiteExtra_equivalent : Equivalent whiteExtra (fun d => rho (volume (side d))) :=
  equivalent_of_span_rate cube_width_growth (by norm_num : (0:ℚ)<521)
    (fun _ => pow_pos betaPos _) whiteExtra_relative

end Grid.Cube
