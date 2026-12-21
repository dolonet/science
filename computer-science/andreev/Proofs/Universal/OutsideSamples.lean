import AddressSetTime
import ExternalTime
import PairSolve

namespace Andreev.Bit

open Andreev.Two DG29.TraceControls

noncomputable def outsideNumber {K : Type} (k : Numbering K) (T : Finset K) :
    Numbering (Outside T) := k.subtype (fun a => a ∉ T)

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X Y D R : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (K i)] [∀ i, CharP (K i) 2]
  [∀ i, Algebra Bit (K i)] [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {z : ∀ i, Numbering (Y i)}
  {T : ∀ i, Finset (K i)} {S : ∀ i, RowSystem (F i) (K i) (X i) (Y i) (D i) (R i) (T i)}
  {l m : I → ℕ}

theorem RowTime.outsideSet (h : RowTime x e z f k S) (ks : SizeTime x k) :
    TestTime x k (fun i a => a ∉ T i) := by
  refine TestTime.build _ ks ?_
  intro J B _ y s a env ha
  exact (((h.addressSet ks).pull s env).apply ha).truthNot

theorem RowTime.checksTable (h : RowTime x e z f k S) (ops : FieldTime x k)
    (ns : WordTime x (fun i => marks (3 * l i))) (ms : WordTime x (fun i => marks (m i)))
    (size : ∀ i, Fintype.card (K i) = 2 ^ (2 * m i)) (num : Numbering Bit) :
    MatrixTime x (fun i => outsideNumber (k i) (T i))
      (fun i => (Numbering.fin (3 * l i)).prod (k i)) (fun _ => num)
      (fun i r c => check (size i) (l i) (T i) r.val (allMono (K i) (3 * l i) c)) := by
  have ds : SizeTime x (fun i => Numbering.fin (3 * l i)) := ns
  have field : FieldTime x (fun _ => num) := FieldTime.fixedField num
  have outs := h.outsideSet ops.size
  refine MatrixTime.build _ (outs.sizeSubtype ops.size) (ds.prod ops.size) field.size ?_
  intro J B _ y s r c env hr hc
  have o := ops.pull s env
  have a := (outs.pull s env).subtypeVal o.size hr
  have v := o.sampleMono a (n := fun j => 3 * l (s j)) (a := fun j => (c j).1)
    (hc.fst o.size) (hc.snd o.size)
  exact o.symbolCheck (fun j => size (s j)) (env.trans (ms.reindex s)) num
    ((h.addressSet ops.size).pull s env) a v

#print axioms RowTime.outsideSet
#print axioms RowTime.checksTable

end Andreev.Bit
