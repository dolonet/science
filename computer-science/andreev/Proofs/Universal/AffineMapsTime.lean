import AffineFamily
import ReflectionList
import RoutePredicate

namespace Andreev.Bit

open Andreev.Two Andreev.Two.Affine

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] {f : ∀ i, Numbering (F i)}

private theorem reflectionSumCases {V W : I → Type}
    {v : ∀ i, Numbering (V i)} {w : ∀ i, Numbering (W i)}
    {u : ∀ i, V i ⊕ W i} (r : ∀ i, V i ⊕ W i → Reflection (F i))
    (hv : SizeTime x v) (hu : ValueTime x (fun i => (v i).sum (w i)) u)
    (left : ValueTime
      (fun q : (i : I) × {a : V i // u i = Sum.inl a} => x q.1)
      (fun q => v q.1) (fun q => q.2.val) →
      ReflectionTime (fun q => x q.1) (fun q => f q.1)
        (fun q : (i : I) × {a : V i // u i = Sum.inl a} => r q.1 (.inl q.2.val)))
    (right : ValueTime
      (fun q : (i : I) × {a : W i // u i = Sum.inr a} => x q.1)
      (fun q => w q.1) (fun q => q.2.val) →
      ReflectionTime (fun q => x q.1) (fun q => f q.1)
        (fun q : (i : I) × {a : W i // u i = Sum.inr a} => r q.1 (.inr q.2.val))) :
    ReflectionTime x f (fun i => r i (u i)) := by
  let L := (i : I) × {a : V i // u i = Sum.inl a}
  let R := (i : I) × {a : W i // u i = Sum.inr a}
  have coeff (p : ∀ i, Reflection (F i) → F i)
      (hl : ValueTime (fun q : L => x q.1) (fun q => v q.1) (fun q => q.2.val) →
        ValueTime (fun q : L => x q.1) (fun q => f q.1)
          (fun q => p q.1 (r q.1 (.inl q.2.val))))
      (hr : ValueTime (fun q : R => x q.1) (fun q => w q.1) (fun q => q.2.val) →
        ValueTime (fun q : R => x q.1) (fun q => f q.1)
          (fun q => p q.1 (r q.1 (.inr q.2.val)))) :
      ValueTime x f (fun i => p i (r i (u i))) := by
    refine ValueTime.sumCases hv hu ?_ ?_
    · intro a
      exact (hl a).congr (fun _ => rfl) (fun q => by simp only [q.2.property])
    · intro a
      exact (hr a).congr (fun _ => rfl) (fun q => by simp only [q.2.property])
  exact ⟨coeff (fun _ t => t.a) (fun a => (left a).a) (fun a => (right a).a),
    coeff (fun _ t => t.b) (fun a => (left a).b) (fun a => (right a).b),
    coeff (fun _ t => t.c) (fun a => (left a).c) (fun a => (right a).c)⟩

private theorem affineReciprocalTime (h : FieldTime x f)
    {ξ : ∀ i, F i} (hz : ValueTime x f ξ) (nz : ∀ i, ξ i ≠ 0)
    {p : I → Bool × Bool}
    (hp : ValueTime x (fun _ => Numbering.bool.prod Numbering.bool) p) :
    ReflectionTime x f (fun i => reciprocal (factor (ξ i) (p i)) (factor_ne (ξ i) (nz i) (p i))) := by
  have width : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x (marks 2)
  have first := ValueTime.cond (hp.fst width).toSymbol hz h.one
  have second := ValueTime.cond (hp.snd width).toSymbol (h.mul hz hz) h.one
  refine ⟨h.zero, ?_, h.one⟩
  refine (h.mul first second).congr (fun _ => rfl) ?_
  intro i
  simp only [reciprocal, factor, multiplier, pow_two]

private theorem affineSlideTime (h : FieldTime x f) {e : ∀ i, F i}
    (he : ValueTime x f e) : ReflectionTime x f (fun i => slide (e i)) := by
  have hn := h.neg h.one
  have good := (he.eq h.zero).truthNot.truthOr (hn.eq h.one).truthNot
  refine ⟨(ValueTime.cond good hn h.zero).congr (fun _ => rfl) ?_,
    (ValueTime.cond good he h.one).congr (fun _ => rfl) ?_,
    (ValueTime.cond good h.zero h.one).congr (fun _ => rfl) ?_⟩
  all_goals
    intro i
    by_cases hi : e i ≠ 0 ∨ (-1 : F i) ≠ 1 <;>
      simp only [truthBit_iff, slide, hi, if_true, if_false, dite_true, dite_false, reciprocal]

variable {J E : I → Type} {j : ∀ i, Numbering (J i)} {z : ∀ i, Numbering (E i)}
  {r : ∀ i, J i → Reflection (F i)} {b : ∀ i, E i → F i} {ξ : ∀ i, F i}

theorem FieldTime.affineMaps (h : FieldTime x f) (js : SizeTime x j) (es : SizeTime x z)
    (hr : ReflectionList x j f r) (hz : ValueTime x f ξ) (nz : ∀ i, ξ i ≠ 0)
    (hb : MapTime x z f b) :
    ReflectionList x (fun i => (j i).sum ((Numbering.bool.prod Numbering.bool).sum (z i)))
      f (fun i => maps (r i) (ξ i) (nz i) (b i)) := by
  have width : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x (marks 2)
  refine ReflectionList.build _ (js.sum ((width.prod width).sum es)) h.size ?_
  intro T C _ y s u env hu
  refine reflectionSumCases (fun t => maps (r (s t)) (ξ (s t)) (nz (s t)) (b (s t)))
    (js.pull s env) hu ?_ ?_
  · intro arg
    let l (q : (t : T) × {a : J (s t) // u t = Sum.inl a}) := q.1
    exact (hr.pull (s ∘ l) (env.reindex l)).apply
      (h.size.pull (s ∘ l) (env.reindex l)) arg
  · intro arg
    let R := (t : T) × {a : (Bool × Bool) ⊕ E (s t) // u t = Sum.inr a}
    let l (q : R) := q.1
    have pairWidth := (width.prod width).pull (s ∘ l) (env.reindex l)
    refine reflectionSumCases
      (fun q v => maps (r (s (l q))) (ξ (s (l q))) (nz (s (l q))) (b (s (l q))) (.inr v))
      pairWidth arg ?_ ?_
    · intro p
      let k (q : (w : R) × {a : Bool × Bool // w.2.val = Sum.inl a}) := l q.1
      exact affineReciprocalTime (h.pull (s ∘ k) (env.reindex k))
        (hz.pull (s ∘ k) (env.reindex k)) (fun q => nz (s (k q))) p
    · intro e
      let k (q : (w : R) × {a : E (s (l w)) // w.2.val = Sum.inr a}) := l q.1
      have field := h.pull (s ∘ k) (env.reindex k)
      exact affineSlideTime field ((hb.pull (s ∘ k) (env.reindex k)).apply field.size e)

#print axioms Andreev.Bit.FieldTime.affineMaps

end Andreev.Bit
