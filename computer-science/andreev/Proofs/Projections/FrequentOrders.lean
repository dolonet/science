import ArcSubstitution
import DegreeWindow

namespace Andreev.Cuts

open DG29.NW

variable (K : ℕ → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)] (q k : ℕ → ℕ)

/-- For each large size, the same field serves all verifiers up to that size. -/
def FrequentVerifiers : Prop :=
  ∃ A : ℝ, 1 < A ∧ ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
    ∃ i, (q i : ℝ) ≤ (s : ℝ)^A ∧ RealizesAll (K i) (k (q i)) s

/-- The Lean index n denotes cycles on n + 2 vertices. -/
def FrequentCycles : Prop :=
  ∃ A : ℝ, 1 < A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n+2 →
    ∃ i, (q i : ℝ) ≤ ((n+2 : ℕ) : ℝ)^A ∧ PositiveImage (K i) (k (q i)) (HC ℝ n)

#print axioms FrequentVerifiers
#print axioms FrequentCycles

end Andreev.Cuts
