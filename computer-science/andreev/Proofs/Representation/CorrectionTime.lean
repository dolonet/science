import MatrixTime
import PivotStep

namespace Andreev.Bit

open Matrix

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {R C K : I → Type} {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)}
  {k : ∀ i, Numbering (K i)}
  {M : ∀ i, Matrix (R i) (C i) (K i)} {L : ∀ i, Matrix (C i) (R i) (K i)}
  [∀ i, Field (K i)]

theorem FieldTime.delta {a b : ∀ i, R i} (t : FieldTime x k)
    (ha : ValueTime x e a) (hb : ValueTime x e b) :
    ValueTime x k (fun i => @ite (K i) (a i = b i) (Classical.propDecidable _) 1 0) := by
  refine (ValueTime.cond (ha.eq hb) t.one t.zero).congr (fun _ => rfl) ?_
  intro i
  by_cases hh : a i = b i <;> simp [truthBit, hh]

variable [∀ i, Fintype (R i)] [∀ i, Fintype (C i)]

theorem MatrixTime.residualTime (h : MatrixTime x e f k M) (l : MatrixTime x f e k L)
    (rows : SizeTime x e) (cols : SizeTime x f) (field : FieldTime x k)
    {b : ∀ i, R i → K i} (hb : MapTime x e k b) :
    MapTime x e k (fun i => residual (M i) (L i) (b i)) := by
  have pred := h.mulVec rows cols field (l.mulVec cols rows field hb)
  refine MapTime.build _ rows field.size ?_
  intro J B _ y s v env arg
  have t := field.pull s env
  exact t.sub ((hb.pull s env).apply t.size arg) ((pred.pull s env).apply t.size arg)

theorem MatrixTime.correctionTime (h : MatrixTime x e f k M) (l : MatrixTime x f e k L)
    (rows : SizeTime x e) (cols : SizeTime x f) (field : FieldTime x k)
    {c : ∀ i, C i} {r : ∀ i, R i} (hc : ValueTime x f c) (hr : ValueTime x e r) :
    MatrixTime x f e k (fun i => correction (M i) (L i) (c i) (r i)) := by
  have col := h.col rows cols field.size hc
  have denom := (h.residualTime l rows cols field col).apply field.size hr
  have image := l.mulVec cols rows field col
  have product := h.mul l rows cols rows field
  refine MatrixTime.build _ cols rows field.size ?_
  intro J B _ y s a b env ha hb
  have t := field.pull s env
  have width := rows.pull s env
  have old := (l.pull s env).apply width t.size ha hb
  have left := t.sub (t.delta ha (hc.pull s env)) ((image.pull s env).apply t.size ha)
  have pick := hr.pull s env
  have right := t.sub (t.delta pick hb) ((product.pull s env).apply width t.size pick hb)
  exact t.add old (t.div (t.mul left right) (denom.pull s env))

#print axioms FieldTime.delta
#print axioms MatrixTime.residualTime
#print axioms MatrixTime.correctionTime

end Andreev.Bit
