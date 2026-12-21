import AffineSitesTime
import MatrixTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F X U : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (F i)]
  {f : ∀ i, Numbering (F i)} {e : ∀ i, Numbering (X i)} {z : ∀ i, Numbering (U i)}
  {ξ : ∀ i, F i} {u : ∀ i, X i ↪ F i} {a : ∀ i, U i ↪ X i}

private theorem markBitSize : SizeTime x (fun _ => Numbering.bool) :=
  WordTime.fixed x (marks 2)

private theorem markPairTime {v : ∀ i, X i}
    (h : FieldTime x f) (xs : SizeTime x e)
    (hu : MapTime x e f (fun i b => u i b)) (hz : ValueTime x f ξ)
    (hv : ValueTime x e v) (tag : Bool) :
    ValueTime x (fun _ => Numbering.bool.prod Numbering.bool)
      (fun i => (tag, Andreev.Two.Affine.mark (u i) (ξ i) (v i))) :=
  ((WordTime.fixed x [tag]).toValue Numbering.bool).pair (h.mark xs hu hz hv) markBitSize

private theorem fieldIndicatorTime {p : I → Prop} [∀ i, Decidable (p i)]
    (h : FieldTime x f) (hp : WordTime x (fun i => [truthBit (p i)])) :
    ValueTime x f (fun i => if p i then 1 else 0) := by
  simpa only [truthBit_iff] using ValueTime.cond hp h.one h.zero

theorem FieldTime.firstMarks [∀ i, Fintype (U i)] [∀ i, DecidableEq (X i)]
    (h : FieldTime x f) (xs : SizeTime x e) (us : SizeTime x z)
    (hu : MapTime x e f (fun i b => u i b)) (ha : MapTime x z e (fun i b => a i b))
    (hz : ValueTime x f ξ) :
    MatrixTime x e (fun _ => Numbering.bool.prod Numbering.bool) f
      (fun i y p => ∑ v, if a i v = y ∧
        p = (false, Andreev.Two.Affine.mark (u i) (ξ i) (a i v)) then 1 else 0) := by
  refine MatrixTime.build _ xs (markBitSize.prod markBitSize) h.size ?_
  intro J B _ y s r p env hr hp
  refine (h.pull s env).sum (us.pull s env) (fun j v => if a (s j) v = r j ∧
    p j = (false, Andreev.Two.Affine.mark (u (s j)) (ξ (s j)) (a (s j) v))
    then 1 else 0) ?_
  intro T C _ w t v input hv
  have source := input.trans (env.reindex t)
  have field := h.pull (s ∘ t) source
  have size := xs.pull (s ∘ t) source
  have site := (ha.pull (s ∘ t) source).apply size hv
  have pair := markPairTime field size (hu.pull (s ∘ t) source)
    (hz.pull (s ∘ t) source) site false
  exact fieldIndicatorTime field
    ((site.eq (hr.pull t input)).truthAnd ((hp.pull t input).eq pair))

theorem FieldTime.middleMarks
    (h : FieldTime x f) (xs : SizeTime x e) (us : SizeTime x z)
    (hu : MapTime x e f (fun i b => u i b)) (ha : MapTime x z e (fun i b => a i b))
    (hz : ValueTime x f ξ) :
    MatrixTime x z (fun _ => Numbering.bool.prod Numbering.bool) f
      (fun i v p => if p = (true, Andreev.Two.Affine.mark (u i) (ξ i) (a i v)) then 1 else 0) := by
  refine MatrixTime.build _ us (markBitSize.prod markBitSize) h.size ?_
  intro J B _ y s v p env hv hp
  have field := h.pull s env
  have size := xs.pull s env
  have site := (ha.pull s env).apply size hv
  have pair := markPairTime field size (hu.pull s env) (hz.pull s env) site true
  exact fieldIndicatorTime field (hp.eq pair)

end Andreev.Bit

#print axioms Andreev.Bit.FieldTime.firstMarks
#print axioms Andreev.Bit.FieldTime.middleMarks
