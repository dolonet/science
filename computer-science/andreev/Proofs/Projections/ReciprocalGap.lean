import OrderDensity

namespace Andreev.Cuts

/-- Two strict intermediate exponents leave room for constants and logarithms. -/
theorem reciprocal_gap {α ε : ℝ} (pos : 0 < α) (he : 0 < ε) :
    (∃ β δ : ℝ, 0 < β ∧ 0 < δ ∧ β < α-δ ∧ 1/β < 1/α+ε) ∧
    (∃ β δ : ℝ, 0 < β ∧ 0 < δ ∧ α+δ < β ∧ 1/α-ε ≤ 1/β) := by
  have inv : 0 < 1/α := by positivity
  constructor
  · let γ := 1/α + ε/2
    have low : 1/α < γ := by dsimp [γ]; linarith
    have high : γ < 1/α + ε := by dsimp [γ]; linarith
    have gp := inv.trans low
    have small := (one_div_lt pos gp).mp low
    refine ⟨1/γ,(α-1/γ)/2,by positivity,by linarith,by linarith,?_⟩
    rwa [one_div_one_div]
  · let γ := max (1/α-ε) (1/α/2)
    have low : 1/α-ε ≤ γ := le_max_left _ _
    have high : γ < 1/α := max_lt (by linarith) (by linarith)
    have gp : 0 < γ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have big := (lt_one_div gp pos).mp high
    refine ⟨1/γ,(1/γ-α)/2,by positivity,by linarith,by linarith,?_⟩
    rwa [one_div_one_div]

#print axioms reciprocal_gap

end Andreev.Cuts
