import SolveTime
import OrderedPairTime

namespace Andreev.Bit

open Andreev.Two Matrix

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K C R : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (C i)] [∀ i, Fintype (R i)]
  {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)} {k : ∀ i, Numbering (K i)}

private theorem mulVec_columns (p : ∀ i, (C i → K i) ≃ₗ[K i] (R i → K i))
    (i : I) (z : C i → K i) :
    (fun a r => p i (Pi.basisFun (K i) (C i) r) a) *ᵥ z = p i z := by
  have hz : synthesize (K i) (Pi.basisFun (K i) (C i)) z = z := by
    change (∑ r, z r • Pi.basisFun (K i) (C i) r) = z
    simpa only [Pi.basisFun_repr] using (Pi.basisFun (K i) (C i)).sum_repr z
  simpa only [hz, generatorMatrix, LinearEquiv.coe_coe] using
    (on_generators (Pi.basisFun (K i) (C i)) (p i).toLinearMap z).symm

/-- Apply the equivalence by multiplying its matrix of basis columns by the input vector. -/
theorem MatrixTime.forwardColumns (p : ∀ i, (C i → K i) ≃ₗ[K i] (R i → K i))
    (M : MatrixTime x e f k (fun i a r => p i (Pi.basisFun (K i) (C i) r) a))
    (rs : SizeTime x e) (cs : SizeTime x f) (field : FieldTime x k)
    {v : ∀ i, C i → K i} (hv : MapTime x f k v) :
    MapTime x e k (fun i => p i (v i)) := by
  convert M.mulVec rs cs field hv using 1
  funext i
  exact (mulVec_columns p i (v i)).symm

/-- Apply the inverse equivalence by solving the system with the same basis columns. -/
theorem MatrixTime.inverseColumns (p : ∀ i, (C i → K i) ≃ₗ[K i] (R i → K i))
    (M : MatrixTime x e f k (fun i a r => p i (Pi.basisFun (K i) (C i) r) a))
    (rs : SizeTime x e) (cs : SizeTime x f) (field : FieldTime x k)
    {v : ∀ i, R i → K i} (hv : MapTime x e k v) :
    MapTime x f k (fun i => (p i).symm (v i)) := by
  refine M.uniqueSolution rs cs field hv ?_
  intro i z
  rw [mulVec_columns]
  constructor
  · intro h
    simpa only [LinearEquiv.symm_apply_apply] using congrArg (p i).symm h
  · rintro rfl
    exact (p i).apply_symm_apply (v i)

#print axioms Andreev.Bit.MatrixTime.forwardColumns
#print axioms Andreev.Bit.MatrixTime.inverseColumns

end Andreev.Bit
