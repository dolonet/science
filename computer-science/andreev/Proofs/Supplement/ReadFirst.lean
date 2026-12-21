import EvalBelow
import AddressSetTime
import RootSampleTime
import AnswerTable
import DirectAnswer

namespace Andreev.Bit

open Andreev.Two DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X Y D R : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {z : ∀ i, Numbering (Y i)}
  {T : ∀ i, Finset (K i)} {S : ∀ i, RowSystem (F i) (K i) (X i) (Y i) (D i) (R i) (T i)}
  {n : I → ℕ} {U : ∀ i, Poly (K i) (n i)}

theorem RowTime.directFirst (h : RowTime x e z f k S) (fs : SizeTime x f)
    (ops : FieldTime x k) (ns : WordTime x (fun i => marks (n i)))
    (hu : MapTime x (fun i => Numbering.fin (n i)) k (fun i j => (U i).val.coeff j.val)) :
    MapTime x e f (fun i => (S i).polyFirst (U i).val) := by
  refine MapTime.build _ h.xs fs ?_
  intro J B _ y s a env ha
  have fld := ops.pull s env
  have rows := h.pull s env
  have small := fs.pull s env
  have addr := (rows.siteAddress fld.size).apply fld.size ha
  have value := fld.evalBelow (env.trans (ns.reindex s)) (U := fun j => U (s j))
    (hu.pull s env) addr
  exact (rows.sampleSite fld.size small ha value).fst small

variable [∀ i, Fintype (K i)] [∀ i, CharP (K i) 2]
  [∀ i, Algebra Bit (F i)] [∀ i, Algebra Bit (K i)] [∀ i, IsScalarTower Bit (F i) (K i)]

theorem RowTime.rootFirst (h : RowTime x e z f k S) (fs : SizeTime x f)
    (ops : FieldTime x k) (ns : WordTime x (fun i => marks (n i)))
    (hu : MapTime x (fun i => Numbering.fin (n i)) k (fun i j => (U i).val.coeff j.val)) :
    MapTime x e f (fun i => (S i).first (n i) (U i)) := by
  refine MapTime.build _ h.xs fs ?_
  intro J B _ y s a env ha
  have fld := ops.pull s env
  have rows := h.pull s env
  have small := fs.pull s env
  have addr := (rows.siteAddress fld.size).apply fld.size ha
  have value := fld.evalBelow (env.trans (ns.reindex s)) (U := fun j => U (s j))
    (hu.pull s env) addr
  exact (rows.sampleSite fld.size small ha (fld.squareRoot value)).fst small

#print axioms RowTime.directFirst
#print axioms RowTime.rootFirst

end Andreev.Bit
