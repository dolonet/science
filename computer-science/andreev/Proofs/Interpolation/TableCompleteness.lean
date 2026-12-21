import PrescribedTime
import BuilderTransfer

namespace Andreev.Bit

open DG285.Plane

/-- Parsimonious reductions from fixed-length witness relations. Both modes
use the uniform construction proved in prescribed_time. -/
theorem matrix_reduction (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime) (nz : Bool)
    {k : ℕ → ℕ} (cap : WordTime marks (fun q => marks (k q)))
    (B : ℕ) (hk : ∀ q ≥ B, johnson q ≤ k q ∧ k q ≤ q / 3) :
    WitnessReduction (matrixWitness u nz k) := by
  obtain ⟨w,_,_,build⟩ := prescribed_time
  cases nz with
  | false => exact plain_reduction (w := w) u hu cap B hk build.cells
  | true => exact nonzero_reduction u hu cap B hk build

/-- Decision and counting for full tables, including the variant with
a zero entry in every list and only nonzero polynomials counted. -/
theorem matrix_complete (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime) (nz : Bool)
    {k : ℕ → ℕ} (cap : WordTime marks (fun q => marks (k q)))
    (range : ∀ q, 1 < q → k q < q) (B : ℕ)
    (hk : ∀ q ≥ B, johnson q ≤ k q ∧ k q ≤ q / 3) :
    DecisionComplete (matrixExists u nz k) ∧ CountingComplete (matrixCount u nz k) := by
  obtain ⟨_,_,_,build⟩ := prescribed_time
  exact build.transfer u hu nz cap range B hk

theorem johnson_complete (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime) (nz : Bool) :
    DecisionComplete (matrixExists u nz johnson) ∧
      CountingComplete (matrixCount u nz johnson) := by
  obtain ⟨_,_,_,build⟩ := prescribed_time
  exact build.johnson_transfer u hu nz

theorem johnson_primes (nz : Bool) :
    DecisionComplete (matrixExists .primes nz johnson) ∧
      CountingComplete (matrixCount .primes nz johnson) :=
  johnson_complete .primes (fun _ h => nomatch h) nz

theorem johnson_powers (p : ℕ) (hp : p.Prime) (nz : Bool) :
    DecisionComplete (matrixExists (.powers p) nz johnson) ∧
      CountingComplete (matrixCount (.powers p) nz johnson) :=
  johnson_complete (.powers p) (by intro r h; cases h; exact hp) nz

#print axioms matrix_reduction
#print axioms matrix_complete
#print axioms johnson_complete
#print axioms johnson_primes
#print axioms johnson_powers

end Andreev.Bit
