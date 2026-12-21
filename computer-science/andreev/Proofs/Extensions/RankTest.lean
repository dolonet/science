import RankTime
import PolyEqual

namespace Andreev.Bit

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {R C K : I → Type} {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)}
  {k : ∀ i, Numbering (K i)} {M : ∀ i, Matrix (R i) (C i) (K i)}
  [∀ i, Field (K i)] [∀ i, Fintype (R i)] [∀ i, Fintype (C i)]

/-- Test column independence by comparing the column count with the rank. -/
theorem MatrixTime.columnsIndependent (h : MatrixTime x e f k M)
    (rows : SizeTime x e) (cols : SizeTime x f) (field : FieldTime x k) :
    WordTime x (fun i => [truthBit (LinearIndependent (K i) (fun j r => M i r j))]) := by
  have rank := h.rankTime rows cols field (fun _ => rfl)
  refine (WordTime.equal cols rank).congr (fun _ => rfl) ?_
  intro i
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, truthBit_iff, linearIndependent_iff_card_eq_finrank_span]
  rw [Fintype.card_congr (f i).elem.symm, Fintype.card_fin]
  rfl

/-- Test column independence for a square matrix. -/
theorem MatrixTime.independent {M : ∀ i, Matrix (R i) (R i) (K i)}
    (h : MatrixTime x e e k M) (rows : SizeTime x e) (field : FieldTime x k) :
    WordTime x (fun i => [truthBit (LinearIndependent (K i) (fun j r => M i r j))]) :=
  h.columnsIndependent rows rows field

#print axioms MatrixTime.columnsIndependent
#print axioms MatrixTime.independent

end Andreev.Bit
