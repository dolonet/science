import Grid.EstimatesSampleLimits

/-! The rate on binary cubes. With n = 2t, the decay factor
(sqrt 3 / 2)^n is the rational number (3/4)^t. -/
namespace Grid.Cube
open Estimates

theorem rate : ∃ d₀ : ℕ, ∀ d ≥ d₀,
    0 ≤ multipleFraction (side d) ∧ multipleFraction (side d) ≤
      (volume (side d) : ℚ)*(3/4:ℚ)^(volume (side d)/2) := by
  obtain ⟨m,hm⟩ := denominator (1/2) (by norm_num)
  refine ⟨m,fun d hd => ?_⟩
  have hp := (abs_lt.mp (hm d hd)).1
  have hi : 1/2 < many d / main d := by linarith only [hp]
  rw [lt_div_iff (main_pos d)] at hi
  have h : rho (2*width d) ≤ many d := by
    rw [main] at hi
    linarith only [hi]
  have hpos : 0 < many d := lt_of_lt_of_le (pow_pos betaPos _) h
  rw [normalized_multiple (positive d) (twopos d),size]
  change 0 ≤ num d / many d ∧ num d / many d ≤ _
  refine ⟨div_nonneg (numerator d).1 hpos.le,(div_le_iff hpos).mpr ?_⟩
  apply (numerator d).2.trans
  rw [scale,Nat.mul_div_cancel_left _ (by decide : 0 < 2),Nat.cast_mul,Nat.cast_ofNat,
    mul_comm (rho _),← mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Grid.Cube
