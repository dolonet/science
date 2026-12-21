import PaperRepresentation
import PaperMatrices
import PaperScoped

namespace Andreev.Paper

open Andreev.Bit DG285.Plane

/-- Corollary 1. Both modes and both restricted sequences are included.
PrimeCaps and PowerCaps need the degree algorithm and the eventual bounds
only on the specified sequence. The last two clauses give the global
version and its exact Johnson specialization without any cap premise. -/
theorem corollary1 :
    (∀ u nz k, MatrixMeaning u nz k) ∧ PrimeCaps ∧ PowerCaps ∧
    ∀ u : FieldScope, (∀ p, u = .powers p → p.Prime) → ∀ nz : Bool,
      (∀ k : ℕ → ℕ, WordTime marks (fun q => marks (k q)) →
        (∀ q, 1 < q → k q < q) → ∀ B : ℕ, (∀ q ≥ B, johnson q ≤ k q ∧ k q ≤ q / 3) →
        DecisionComplete (matrixExists u nz k) ∧ CountingComplete (matrixCount u nz k)) ∧
      DecisionComplete (matrixExists u nz johnson) ∧
      CountingComplete (matrixCount u nz johnson) := by
  obtain ⟨w,_,_,build⟩ := theorem1.2
  obtain ⟨primes,powers⟩ := scoped_caps build
  exact ⟨matrixMeaning,primes,powers,fun u hu nz =>
    ⟨fun _ cap legal B tail => build.transfer u hu nz cap legal B tail,
      build.johnson_transfer u hu nz⟩⟩

#print axioms corollary1

end Andreev.Paper
