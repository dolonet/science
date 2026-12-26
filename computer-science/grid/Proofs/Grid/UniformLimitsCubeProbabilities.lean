import Grid.UniformLimitsCubeAsymptotic

/-! The four conditional entries of Corollary 14 on a binary cube. -/
namespace Grid.Cube
open Finset Estimates

private theorem multiple_den (d : ℕ) :
    ((multipleSample (screen (side d))).card:ℚ)/3^volume (side d) = many d := by
  let n := side d
  have hx : (screen n).Nonempty := ⟨n,full d⟩
  have h := multiple_card (axes (Fin (d+1))) hx
  rw [screen_card] at h
  have hh : ((multipleSample (screen n)).card:ℚ)+3^volume n =
      (searches (screen n)).card+1 := by exact_mod_cast h
  have hdiv := congrArg (fun q : ℚ => q / 3^volume n) hh
  have hn : (3:ℚ)^volume n ≠ 0 := by positivity
  change _ = (counts n).r-1+mu (2*width d)
  rw [← size,counts,mu,div_pow,one_pow]
  simp only [add_div,div_self hn] at hdiv
  linarith only [hdiv]

private theorem invariant_sample_norms (d : ℕ) :
    let n := side d
    let X := screen n
    ((White.stablePart X (sample X)).card:ℚ)/3^volume n = num d+whiteExtra d ∧
      ((White.stablePart X (multipleSample X)).card:ℚ)/3^volume n = num d+whiteExtra d := by
  let n := side d
  let X := screen n
  have hx : 1 < X.card := by dsimp only [X]; rw [screen_card]; exact twopos d
  have hS : sample X ⊆ searches X := fun f hf => mem_searches.mpr (mem_sample.mp hf).1
  have hM : multipleSample X ⊆ searches X := (multiple_sub (axes (Fin (d+1))) hx).1.trans hS
  have hs : ((sample X ∩ good X).card:ℚ)/3^volume n = num d := (sample_ratios (positive d) (twopos d)).1
  obtain ⟨hw₁,hw₂⟩ := white_sample_counts X hx
  dsimp only
  constructor
  · rw [invariant_sample_numerator hS,Nat.cast_add,add_div,hs,hw₁]
    rfl
  · rw [invariant_sample_numerator hM,Nat.cast_add,add_div,shared_numerator (axes (Fin (d+1))) hx,hs,hw₂]
    rfl

private theorem movable_dictionary_factor (d : ℕ) :
    faceMain d / movableMain d = (1/2:ℚ)^(width d+1) := by
  let t := width d
  have h : mu t = lam t*rho t := by rw [mu,lam,rho,← mul_pow]; norm_num [beta]
  have hne : 2*(d+1:ℚ)*rho t ≠ 0 := by
    exact mul_ne_zero (by positivity) (pow_pos betaPos _).ne'
  rw [faceMain_eq,movableMain_eq,show width d = t from rfl,h,lam,pow_succ,div_eq_iff hne]
  ring

private theorem multiple_dictionary_factor (d : ℕ) :
    faceMain d / main d = (d+1:ℚ)/2*(3/4:ℚ)^width d := by
  rw [faceMain_eq,scale,show main d = 2*rho (2*width d) from rfl,
    div_eq_iff (show 2*rho (2*width d) ≠ 0 from (main_pos d).ne')]
  ring

private theorem movable_invariant_factor (d : ℕ) :
    rho (volume (side d)) / movableMain d = rho (width d)/(2*(d+1:ℚ)) := by
  have h : rho (volume (side d)) = rho (width d)*rho (width d) := by
    rw [size,two_mul,rho,pow_add]
    rfl
  have hp : (0:ℚ) < 2*(d+1:ℚ) := by positivity
  have hρ : 0 < rho (width d) := pow_pos betaPos _
  rw [h,movableMain_eq,div_eq_div_iff (mul_pos hp hρ).ne' hp.ne']
  ring

theorem cube_dictionary_movable :
    Equivalent (fun d => movableFraction (side d)) (fun d => (1/2:ℚ)^(width d+1)) := by
  have h := quotient_equivalent cube_numerator_equivalent cube_movable_equivalent
  have he : (fun d => movableFraction (side d)) = fun d => num d/movableMass d := by
    funext d
    exact (sample_ratios (positive d) (twopos d)).2.2
  rw [he]
  simpa only [movable_dictionary_factor] using h

theorem cube_dictionary_multiple :
    Equivalent (fun d => multipleFraction (side d)) (fun d => (d+1:ℚ)/2*(3/4:ℚ)^width d) := by
  have h := quotient_equivalent cube_numerator_equivalent denominator
  have he : (fun d => multipleFraction (side d)) = fun d => num d/many d := by
    funext d
    rw [normalized_multiple (positive d) (twopos d),size]
    rfl
  rw [he]
  simpa only [multiple_dictionary_factor] using h

theorem cube_invariant_movable :
    Equivalent (fun d => invariantMovableFraction (side d)) (fun d => rho (width d)/(2*(d+1:ℚ))) := by
  have h := quotient_equivalent invariant_cube_numerator cube_movable_equivalent
  have he : (fun d => invariantMovableFraction (side d)) = fun d => (num d+whiteExtra d)/movableMass d := by
    funext d
    have hm : ((sample (screen (side d))).card:ℚ)/3^volume (side d) = movableMass d :=
      (sample_ratios (positive d) (twopos d)).2.1
    rw [← (invariant_sample_norms d).1,← hm]
    unfold invariantMovableFraction
    exact (div_div_div_cancel_right _ (by positivity)).symm
  rw [he]
  simpa only [movable_invariant_factor] using h

theorem cube_invariant_multiple :
    Converges (fun d => invariantMultipleFraction (side d)) (1/2) := by
  have h := quotient_equivalent invariant_cube_numerator denominator
  have he : (fun d => invariantMultipleFraction (side d)) = fun d => (num d+whiteExtra d)/many d := by
    funext d
    rw [← (invariant_sample_norms d).2,← multiple_den]
    unfold invariantMultipleFraction
    exact (div_div_div_cancel_right _ (by positivity)).symm
  have hf (d : ℕ) : rho (volume (side d)) / main d = 1/2 := by
    rw [div_eq_iff (main_pos d).ne',size,main]
    ring
  rw [he]
  intro ε hp
  obtain ⟨m,hm⟩ := h (2*ε) (by linarith)
  refine ⟨m,fun d hd => ?_⟩
  have hu := hm d hd
  dsimp only at hu ⊢
  rw [hf,show ((num d+whiteExtra d)/many d)/(1/2)-1 =
    2*((num d+whiteExtra d)/many d-1/2) by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℚ) ≤ 2)] at hu
  linarith only [hu]

end Grid.Cube
