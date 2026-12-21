import PowerArray
import PowerValues

namespace Andreev.Bit

open Andreev.Projection Matrix

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {R K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (R i)]
  {r : ∀ i, Numbering (R i)} {z : ∀ i, Numbering (K i)}
  {k : I → ℕ} {u : ∀ i, R i → K i}
  {P : ∀ i, BoundedPolynomial (K i) (k i)}

/-- In the field numbering, the coefficient array is the tape used by the verifier. -/
theorem bitTape_time_iff :
    WordTime x (fun i => bitTape (z i).elem (P i)) ↔
      MapTime x (fun i => Numbering.fin (k i + 1)) z
        (fun i j => (P i).val.coeff j.val) := Iff.rfl

theorem FieldTime.evaluateRows (h : FieldTime x z) (rows : SizeTime x r)
    (degree : WordTime x (fun i => marks (k i))) (addr : MapTime x r z u)
    (tape : WordTime x (fun i => bitTape (z i).elem (P i))) :
    MapTime x r z (fun i a => (P i).val.eval (u i a)) := by
  have count := degree.add (WordTime.fixed x (marks 1))
  have a := (h.powerArray rows count addr).mulVec rows count h
    (bitTape_time_iff.mp tape)
  simpa only [powerValues_mul] using a

/-- Recover all coefficients from any computable family of sufficiently many distinct
rows of the same polynomial. The table of values may be rectangular. -/
theorem FieldTime.recoverTape (h : FieldTime x z) (rows : SizeTime x r)
    (degree : WordTime x (fun i => marks (k i))) (addr : MapTime x r z u)
    (inj : ∀ i, Function.Injective (u i)) (enough : ∀ i, k i < Fintype.card (R i))
    (values : MapTime x r z (fun i a => (P i).val.eval (u i a))) :
    WordTime x (fun i => bitTape (z i).elem (P i)) := by
  have count := degree.add (WordTime.fixed x (marks 1))
  exact bitTape_time_iff.mpr ((h.powerArray rows count addr).uniqueSolution rows count h
    values (fun i => powerValues_unique _ (inj i) (enough i) (P i)))

#print axioms bitTape_time_iff
#print axioms FieldTime.evaluateRows
#print axioms FieldTime.recoverTape

end Andreev.Bit
