import Grid.CubeLimits

/-! The fixed-dimensional first correction underestimates the partial-search
fraction by an unbounded factor on binary cubes. -/
namespace Grid.Cube
open Estimates Finset

def prediction (d : ℕ) := 2 * faceSum (area (side d)) (1/3)

theorem prediction_eq (d : ℕ) :
    prediction d / main d = (↑(d+1:ℕ) : ℚ)*(3/4:ℚ)^(width d) := by
  simp only [prediction,main,faceSum,area_eq,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  change 2 * (↑(d+1:ℕ) * mu (width d)) / _ = _
  rw [scale]
  have hp := pow_pos betaPos (2*width d)
  unfold rho
  field_simp
  ring

theorem prediction_limit : Converges (fun d => prediction d / main d) 0 := by
  apply cube_error
  intro d
  rw [sub_zero,prediction_eq,abs_of_nonneg (by positivity)]
  have he : (↑(d+1:ℕ):ℚ) ≤ ↑(2^d:ℕ) := by exact_mod_cast width_le d
  exact mul_le_mul_of_nonneg_right (he.trans (le_mul_of_one_le_left
    (by positivity) (by norm_num))) (by positivity)

theorem unbounded_factor (K : ℚ) (hK : 0 < K) :
    ∃ m : ℕ, ∀ d ≥ m, K*prediction d < diff d / (c d).r := by
  obtain ⟨m,hm⟩ := prediction_limit ((1/2)/K) (by positivity)
  obtain ⟨k,hk⟩ := partial_fraction (1/2) (by norm_num)
  refine ⟨max m k,fun d hd => ?_⟩
  have he := (abs_lt.mp (hm d (by omega))).2
  have hi := (abs_lt.mp (hk d (by omega))).1
  dsimp only at he hi
  rw [sub_zero,lt_div_iff hK,mul_comm,← mul_div_assoc] at he
  apply (div_lt_div_right (main_pos d)).mp
  exact he.trans (by linarith only [hi])

end Grid.Cube
