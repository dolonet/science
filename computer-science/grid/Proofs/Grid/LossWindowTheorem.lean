import Grid.LossWindowRelative

/-! The finite bounds specialized to windows in integer lattices. -/

namespace Grid
open Finset White

/-- The probability estimates for actual dictionary and translation-invariant
searches on an arbitrary finite integer-grid window of size at least two. -/
theorem lossWindow_lattice_probability {d : ℕ} (X : Finset (Fin d → ℤ))
    (hn : 1 < X.card) :
    let b := boundary X
    let s := ((searches X).card:ℚ)
    let p := 1-((good X).card:ℚ)/s
    let i := 1-((stablePart X (searches X)).card:ℚ)/s
    (((4/3:ℚ)*(2/3:ℚ)^b-(1/3:ℚ)^X.card)/(1+4*(2/3:ℚ)^b) ≤ p ∧
      p ≤ ((b:ℚ)^2+5*b+16)*(2/3:ℚ)^b) ∧
    (((4/3:ℚ)*(2/3:ℚ)^b-2*(1/3:ℚ)^X.card)/(1+4*(2/3:ℚ)^b) ≤ i ∧
      i ≤ ((b:ℚ)^2+5*b+16)*(2/3:ℚ)^b) := by
  let ord := (Isolation.lexOrder d).toLinearOrder
  have hadd : ∀ x y v : Fin d → ℤ,
      @LT.lt _ ord.toPartialOrder.toPreorder.toLT x y →
        @LT.lt _ ord.toPartialOrder.toPreorder.toLT (x+v) (y+v) := by
    intro x y v h
    obtain ⟨k,he,hlt⟩ := h
    exact ⟨k,fun j hj => congrArg (· + v j) (he j hj),add_lt_add_right hlt _⟩
  exact ⟨lossWindow_probability X (axes (Fin d)) ord hadd hn,
    lossWindow_invariance_probability X (axes (Fin d)) ord hadd hn⟩

end Grid
