import GeneratorImages
import AllMonomials
import PairSolve
import NetTime

namespace Andreev.Bit

open Andreev.Two DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K R F : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, Algebra (F i) (K i)]
  [∀ i, Fintype (R i)] {n : I → ℕ} {k : ∀ i, Numbering (K i)} {e : ∀ i, Numbering (R i)}

/-- Unique polynomial, possibly many representations on generators. -/
theorem MatrixTime.solvePolynomial (p : ∀ i, Poly (K i) (n i) →ₗ[F i] (R i → F i))
    {f : ∀ i, Numbering (F i)} (fld : FieldTime x f)
    (span : ∀ i, Submodule.span (F i) (Set.range (allMono (K i) (n i))) = ⊤)
    (rs : SizeTime x e) (ks : SizeTime x k)
    (ns : WordTime x (fun i => marks (n i)))
    (M : MatrixTime x e (fun i => (Numbering.fin (n i)).prod (k i)) f
      (fun i => generatorMatrix (allMono (K i) (n i)) (p i)))
    {b : ∀ i, R i → F i} (hb : MapTime x e f b)
    (U : ∀ i, Poly (K i) (n i)) (ok : ∀ i v, p i v = b i ↔ v = U i) :
    ∃ w : ∀ i, Fin (n i) × K i → F i,
      MapTime x (fun i => (Numbering.fin (n i)).prod (k i)) f w ∧
        ∀ i, synthesize (F i) (allMono (K i) (n i)) (w i) = U i := by
  refine ⟨_, M.solution rs ((SizeTime.fin ns).prod ks) fld hb,?_⟩
  intro i
  apply (ok i _).mp
  have hw := solve_on_generators (e i) ((Numbering.fin (n i)).prod (k i))
    (allMono (K i) (n i)) (span i) (p i) (U i)
  rwa [(ok i _).mpr rfl] at hw

#print axioms MatrixTime.solvePolynomial

end Andreev.Bit
