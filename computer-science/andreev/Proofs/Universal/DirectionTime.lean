import GreedyTrace
import PickTime

namespace Andreev.Bit

open Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {q : ∀ i, SquareField (F i) (K i)} {n : I → ℕ}
  {α : ∀ i, K i} {t den b : ∀ i, Fin (n i) → K i}

private theorem FieldTime.powerRows (h : FieldTime x k)
    (size : SizeTime x (fun i => Numbering.fin (n i)))
    (ht : MapTime x (fun i => Numbering.fin (n i)) k t)
    (hd : MapTime x (fun i => Numbering.fin (n i)) k den) :
    MatrixTime x (fun i => Numbering.fin (n i)) (fun i => Numbering.fin (n i)) k
      (fun i => powerRows (t i) (den i)) := by
  refine MatrixTime.build _ size size h.size ?_
  intro J B _ y s r c env hr hc
  have field := h.pull s env
  have base := (ht.pull s env).apply field.size hr
  have divisor := (hd.pull s env).apply field.size hr
  have exponent : WordTime y (fun j => marks (c j).val) := hc
  exact field.div (field.pow base exponent) divisor

private theorem QuadraticTime.traceRows (h : QuadraticTime x f k q)
    (size : SizeTime x (fun i => Numbering.fin (n i)))
    (hm : MatrixTime x (fun i => Numbering.fin (n i)) (fun i => Numbering.fin (n i)) k
      (fun i => powerRows (t i) (den i)))
    (hb : MapTime x (fun i => Numbering.fin (n i)) k b) :
    MatrixTime x (fun i => Numbering.fin (n i)) (fun i => Numbering.fin (n i)) k
      (fun i => (q i).traceRows (t i) (den i) (b i)) := by
  refine MatrixTime.build _ size size h.ext.size ?_
  intro J B _ y s r c env hr hc
  have field := h.pull s env
  have factor := (hb.pull s env).apply field.ext.size hr
  have entry := (hm.pull s env).apply (size.pull s env) field.ext.size hr hc
  exact field.lift (field.trace (field.ext.mul factor entry))

/-- The two trace matrices and the trial determinants give the direction table. -/
theorem QuadraticTime.directions [∀ i, DecidableEq (K i)] (h : QuadraticTime x f k q)
    (size : WordTime x (fun i => marks (n i))) (ha : ValueTime x k α)
    (ht : MapTime x (fun i => Numbering.fin (n i)) k t)
    (hd : MapTime x (fun i => Numbering.fin (n i)) k den)
    (hb : MapTime x (fun i => Numbering.fin (n i)) k b) :
    MapTime x (fun i => Numbering.fin (n i)) k (fun i => (q i).directions (α i) (t i) (den i) (b i)) := by
  have width : SizeTime x (fun i => Numbering.fin (n i)) := size
  have powers := h.ext.powerRows width ht hd
  have ratio := h.ext.div ha (h.conj ha)
  have weighted : MapTime x (fun i => Numbering.fin (n i)) k
      (fun i r => b i r * (α i / (q i).σ (α i))) := by
    refine MapTime.build _ width h.ext.size ?_
    intro J B _ y s r env hr
    have field := h.ext.pull s env
    exact field.mul ((hb.pull s env).apply field.size hr) (ratio.pull s env)
  have choice := (h.traceRows width powers hb).pick
    (h.traceRows width powers weighted) powers size h.ext
  refine MapTime.build _ width h.ext.size ?_
  intro J B _ y s r env hr
  refine (ValueTime.cond ((choice.pull s env).apply hr)
    (ha.pull s env) (h.ext.pull s env).one).congr (fun _ => rfl) ?_
  intro j
  apply congrArg (fun value => marks ((k (s j)).rank value).val)
  unfold SquareField.directions
  classical
  exact ite_congr (propext (truthBit_iff _)) (fun _ => rfl) (fun _ => rfl)

#print axioms Andreev.Bit.QuadraticTime.directions

end Andreev.Bit
