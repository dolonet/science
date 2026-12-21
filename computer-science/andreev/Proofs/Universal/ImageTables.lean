import SolveTime
import LeadingTime
import FieldInverse

namespace Andreev.Bit

open Matrix

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {R C K : I → Type} {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)}
  {k : ∀ i, Numbering (K i)} {M : ∀ i, Matrix (R i) (C i) (K i)}
  [∀ i, Field (K i)]

theorem MatrixTime.solveImage
    {L H : I → Type} {g : ∀ i, Numbering (L i)} {d : ∀ i, Numbering (H i)}
    {B : ∀ i, Matrix (R i) (L i) (K i)} {P : ∀ i, Matrix (H i) (C i) (K i)}
    [∀ i, Fintype (R i)] [∀ i, Fintype (C i)]
    (hm : MatrixTime x e f k M) (hb : MatrixTime x e g k B) (hp : MatrixTime x d f k P)
    (rs : SizeTime x e) (cs : SizeTime x f) (ls : SizeTime x g) (hs : SizeTime x d)
    (field : FieldTime x k) :
    MatrixTime x d g k
      (fun i a l => (P i *ᵥ (pivotMatrix (e i) (f i) (M i) *ᵥ fun r => B i r l)) a) := by
  refine MatrixTime.build _ hs ls field.size ?_
  intro J D _ y s a l env ha hl
  have rs' := rs.pull s env
  have cs' := cs.pull s env
  have field' := field.pull s env
  have rhs := (hb.pull s env).col rs' (ls.pull s env) field'.size hl
  have sol := (hm.pull s env).solution rs' cs' field' rhs
  have img := (hp.pull s env).mulVec (hs.pull s env) cs' field' sol
  exact img.apply field'.size ha

theorem MatrixTime.difference {N : ∀ i, Matrix (R i) (C i) (K i)}
    (ha : MatrixTime x e f k M) (hb : MatrixTime x e f k N)
    (rs : SizeTime x e) (cs : SizeTime x f) (field : FieldTime x k) :
    MatrixTime x e f k (fun i r c => M i r c - N i r c) := by
  refine MatrixTime.build _ rs cs field.size ?_
  intro J B _ y s r c env hr hc
  have cs' := cs.pull s env
  have field' := field.pull s env
  exact field'.sub ((ha.pull s env).apply cs' field'.size hr hc)
    ((hb.pull s env).apply cs' field'.size hr hc)

#print axioms Andreev.Bit.MatrixTime.solveImage
#print axioms Andreev.Bit.MatrixTime.difference

end Andreev.Bit
