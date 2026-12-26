import Grid.CubeLimits
import Grid.Squares
import Grid.EstimatesMultiple

/-! # The three samples, expressed entirely as proportions of truth tables -/

namespace Grid.Estimates
open Finset
variable {d : ℕ}

noncomputable def multipleFraction (n : Fin d → ℤ) :=
  ((multipleSample (screen n) ∩ good (screen n)).card:ℚ)/(multipleSample (screen n)).card

noncomputable def movableFraction (n : Fin d → ℤ) :=
  ((sample (screen n) ∩ good (screen n)).card:ℚ)/(sample (screen n)).card

noncomputable def overallFraction (n : Fin d → ℤ) :=
  ((good (screen n)).card:ℚ)/(searches (screen n)).card

theorem normalized_multiple {n : Fin d → ℤ} (hn : ∀ i, 1 ≤ n i)
    (hx : 1 < volume n) :
    multipleFraction n = ((counts n).g-gx n)/((counts n).r-1+mu (volume n)) := by
  rw [multipleFraction,multiple_ratio hn hx]
  have he : (counts n).g-gx n = ((good (screen n)).card-(spanningBlack n:ℚ))/3^volume n := by
    rw [counts,gx,sub_div]
  have hf : (counts n).r-1+mu (volume n) =
      (((searches (screen n)).card:ℚ)-3^volume n+1)/3^volume n := by
    rw [counts,mu,div_pow,one_pow,add_div,sub_div,div_self (by positivity)]
  rw [he,hf,div_div_div_cancel_right _ (by positivity)]

theorem rectangular_samples (R : Rectangles d) :
    Converges (fun j => overallFraction (R.size j)) 1 ∧
    Converges (fun j => movableFraction (R.size j)) 0 ∧
    Converges (fun j => multipleFraction (R.size j)) 1 := by
  refine ⟨representable_limit (d:=fun _ => d) _ _ R.pos R.longest R.growth,
    conditional_limit (d:=fun _ => d) _ _ R.pos R.longest R.growth,?_⟩
  intro ε hε
  obtain ⟨m,hm⟩ := R.multiple_limit ε hε
  obtain ⟨k,hk⟩ := R.growth 2
  refine ⟨max k m, fun j hj => ?_⟩
  have hx : 1 < volume (R.size j) :=
    (hk j (by omega)).trans (volume_large (R.pos j) (R.axis j))
  dsimp only
  rw [normalized_multiple (n:=R.size j) (R.pos j) hx]
  exact hm j (by omega)

theorem binary_samples :
    Converges (fun d => overallFraction (Cube.side d)) 1 ∧
    Converges (fun d => movableFraction (Cube.side d)) 0 ∧
    Converges (fun d => multipleFraction (Cube.side d)) 0 := by
  refine ⟨Cube.samples.1,Cube.samples.2.1,?_⟩
  have he : (fun d => multipleFraction (Cube.side d)) = (fun d => Cube.num d / Cube.many d) := by
    funext d
    rw [normalized_multiple (Cube.positive d) (Cube.twopos d),Cube.size]
    rfl
  rw [he]
  exact Cube.samples.2.2

theorem square_sharp :
    Equivalent (fun j => movableFraction (Square.length j)) (fun j => (1/2:ℚ)^(j+2+1)) := by
  have he : (fun j => movableFraction (Square.length j)) =
      (fun j => Square.series.valid j/Square.series.movable j) := by
    funext j
    have hu : 1 < area (Square.length j) 0 := by rw [Square.sides]; omega
    have hn : ∀ i, 1 ≤ Square.length j i := Square.series.pos j
    have hx : 1 < volume (Square.length j) := hu.trans_le (volume_large hn 0)
    exact (sample_ratios hn hx).2.2
  rw [he]
  exact Square.sharp

end Grid.Estimates
