import KeepTime
import MatrixTime
import TimedAction

namespace Andreev.Bit

open Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F X U J E : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (F i)]
  {f : ∀ i, Numbering (F i)} {e : ∀ i, Numbering (X i)} {z : ∀ i, Numbering (U i)}
  {j : ∀ i, Numbering (J i)} {b : ∀ i, Numbering (E i)}
  {u : ∀ i, X i ↪ F i} {a : ∀ i, U i ↪ X i}
  {r : ∀ i, J i → Reflection (F i)} {w : ∀ i, X i → J i → F i}
  {d : ∀ i, E i → F i} {ξ : ∀ i, F i} {t : ∀ i, U i → E i → F i}

theorem FieldTime.keepOld (h : FieldTime x f) (xs : SizeTime x e) (js : SizeTime x j)
    (hu : MapTime x e f (fun i y => u i y)) (hr : ReflectionList x j f r)
    (hw : MatrixTime x e j f w) :
    MatrixTime x e j f (fun i y l => Affine.keep (u i) ((r i l).act (some (u i y))) (w i y l)) := by
  refine MatrixTime.build _ xs js h.size ?_
  intro T B _ y s row col env hrow hcol
  have field := h.pull s env
  have address := (hu.pull s env).apply field.size hrow
  have reflection := (hr.pull s env).apply field.size hcol
  exact field.keep (xs.pull s env) (hu.pull s env) (reflection.act field address.some)
    ((hw.pull s env).apply (js.pull s env) field.size hrow hcol)

theorem FieldTime.keepLast (h : FieldTime x f) (xs : SizeTime x e) (us : SizeTime x z)
    (es : SizeTime x b) (hu : MapTime x e f (fun i y => u i y))
    (ha : MapTime x z e (fun i v => a i v)) (hz : ValueTime x f ξ)
    (hd : MapTime x b f d) (ht : MatrixTime x z b f t) :
    MatrixTime x z b f (fun i v k => Affine.keep (u i) (some (d i k - ξ i * u i (a i v)))
      (t i v k)) := by
  refine MatrixTime.build _ us es h.size ?_
  intro T B _ y s row col env hrow hcol
  have field := h.pull s env
  have source := (ha.pull s env).apply (xs.pull s env) hrow
  have address := (hu.pull s env).apply field.size source
  have offset := (hd.pull s env).apply field.size hcol
  have target := field.sub offset (field.mul (hz.pull s env) address)
  exact field.keep (xs.pull s env) (hu.pull s env) target.some
    ((ht.pull s env).apply (es.pull s env) field.size hrow hcol)

#print axioms Andreev.Bit.FieldTime.keepOld
#print axioms Andreev.Bit.FieldTime.keepLast

end Andreev.Bit
