import SquareWindow
import ExtWindow

namespace Andreev.Network

open DG29.NW Andreev.Projection

/-- Only the repeated squares must satisfy the eventual lower bound. -/
theorem square_projection (p : ℕ) [Fact p.Prime] (R : Type) [Field R] (k : ℕ → ℕ)
    (hk : ∀ j, k (Fintype.card (extIndex p j)) < Fintype.card (extIndex p j))
    {θ : ℝ} (pos : 0 < θ) (small : θ < 1) (N : ℕ)
    (gap : ∀ j : ℕ, N ≤ j → let q := p^(2^j : ℕ);
      (q : ℝ)^θ ≤ min ((k q : ℝ)+1) ((q : ℝ)-k q)) :
    FormulaVNP R (fun j => extIndex p j × extIndex p j) (ExtNW p R k) ∧
    PProjection (ExtNW p R k) (HC R) :=
  ext_NW_HC_window p R k hk (square_window p k pos small N gap)

#print axioms square_projection

end Andreev.Network
