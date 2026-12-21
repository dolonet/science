import PowerPlan
import PlanReduction

namespace Andreev.Bit

/-- Decision and counting for all sufficiently large powers of a fixed prime
inside a polynomial window, including the zero-in-every-list variant. -/
theorem near_complete (p : ℕ) [hp : Fact p.Prime] (nz : Bool)
    {θ : ℝ} (pos : 0 < θ) {k : ℕ → ℕ}
    (cap : WordTime marks (fun q => marks (k q)))
    (range : ∀ h : ℕ, 0 < h → k (p^h) < p^h) (B : ℕ)
    (gap : ∀ h : ℕ, B ≤ p^h →
      ((p^h : ℕ) : ℝ)^θ ≤ min ((k (p^h) : ℝ)+1) (((p^h : ℕ) : ℝ)-k (p^h))) :
    DecisionComplete (matrixExists (.powers p) nz k) ∧
      CountingComplete (matrixCount (.powers p) nz k) := by
  obtain ⟨a, solve⟩ := power_plan p pos cap range B gap
  have red := solve.reduction nz
  obtain ⟨decide, count⟩ := powers_membership p nz cap range
  exact ⟨red.decision decide, red.counting count⟩

#print axioms near_complete

end Andreev.Bit
