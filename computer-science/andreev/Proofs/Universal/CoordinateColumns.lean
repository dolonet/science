import GeneratorImages
import ImageTables

namespace Andreev.Bit

open Andreev.Two Matrix

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K V C R H : I → Type} [∀ i, Field (K i)] [∀ i, AddCommGroup (V i)]
  [∀ i, Module (K i) (V i)] [∀ i, Fintype (C i)] [∀ i, Fintype (R i)]
  {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)}
  {d : ∀ i, Numbering (H i)} {k : ∀ i, Numbering (K i)}

private theorem timeBasisColumns (rs : SizeTime x e) (field : FieldTime x k) :
    MatrixTime x e e k (fun i a r => Pi.basisFun (K i) (R i) r a) := by
  refine MatrixTime.build _ rs rs field.size ?_
  intro J B _ y s a r env ha hr
  have t := field.pull s env
  refine (ValueTime.cond (hr.eq ha) t.one t.zero).congr (fun _ => rfl) ?_
  intro j
  apply congrArg (fun z : K (s j) => marks ((k (s j)).rank z).val)
  dsimp only
  rw [← Pi.basisFun_repr (R := K (s j)) (η := R (s j))
    (Pi.basisFun (K (s j)) (R (s j)) (r j)) (a j), Basis.repr_self]
  by_cases same : r j = a j
  · rw [← same, Finsupp.single_eq_same]
    simp
  · rw [Finsupp.single_eq_of_ne same]
    exact if_neg (fun h => same ((truthBit_iff _).mp h))

/-- Compute coordinate columns by solving for each basis vector in the spanning family. -/
theorem MatrixTime.coordinateColumns (v : ∀ i, C i → V i)
    (hv : ∀ i, Submodule.span (K i) (Set.range (v i)) = ⊤)
    (p : ∀ i, V i ≃ₗ[K i] (R i → K i)) (g : ∀ i, V i →ₗ[K i] (H i → K i))
    (M : MatrixTime x e f k (fun i => generatorMatrix (v i) (p i).toLinearMap))
    (P : MatrixTime x d f k (fun i => generatorMatrix (v i) (g i)))
    (rs : SizeTime x e) (cs : SizeTime x f) (hs : SizeTime x d) (field : FieldTime x k) :
    MatrixTime x d e k (fun i a r => g i ((p i).symm (Pi.basisFun (K i) (R i) r)) a) := by
  have columns := M.solveImage (timeBasisColumns rs field) P rs cs rs hs field
  convert columns using 1
  funext i a r
  let b := Pi.basisFun (K i) (R i) r
  let w := (p i).symm b
  let z := pivotMatrix (e i) (f i) (generatorMatrix (v i) (p i).toLinearMap) *ᵥ b
  have hw : synthesize (K i) (v i) z = w := by
    apply (p i).injective
    simpa only [w, LinearEquiv.apply_symm_apply, LinearEquiv.coe_coe] using
      solve_on_generators (e i) (f i) (v i) (hv i) (p i).toLinearMap w
  change g i w a = (generatorMatrix (v i) (g i) *ᵥ z) a
  rw [← on_generators, hw]

#print axioms Andreev.Bit.MatrixTime.coordinateColumns

end Andreev.Bit
