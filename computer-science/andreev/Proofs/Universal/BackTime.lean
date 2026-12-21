import GeometryTime
import ImageRows

namespace Andreev.Bit

open Andreev.Two

variable {I U : Type*} {A B : Type} {x : I → List A} {y : U → List B}
  {F K X J : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {j : ∀ i, Numbering (J i)}
  {q : ∀ i, SquareField (F i) (K i)} {u : ∀ i, X i ↪ Option (F i)}
  {r : ∀ i, J i → Reflection (F i)} {g : ∀ i, Geometry (q i) (u i) (r i)}

variable [Fintype A]

theorem GeometryTime.back (h : GeometryTime x e j f k g) :
    MapTime x (fun i => backNumber (X i) (j i)) k (fun i a => (g i).back a) := by
  refine MapTime.build _ h.backSize h.field.ext.size ?_
  intro M C _ w s a env ha
  refine ValueTime.sumCases ((h.xs.batch).pull s env) ha ?_ ?_
  · intro hv
    let l := fun i : (m : M) × {b : Batch (X (s m)) // a m = Sum.inl b} => i.1
    have hl := h.pull (s ∘ l) (env.reindex l)
    have value := hl.field.lift (hl.v.apply hl.field.base.size hv)
    refine value.congr (fun _ => rfl) ?_
    intro i
    simp [l, Function.comp_def, i.2.property, Andreev.Two.Geometry.back]
  · intro hp
    let l := fun i : (m : M) × {b : (J (s m) × Batch (X (s m))) × Bool //
      a m = Sum.inr b} => i.1
    have hl := h.pull (s ∘ l) (env.reindex l)
    have width := WordTime.fixed (fun i => w (l i)) (marks 2)
    have value := hl.t.apply hl.field.ext.size (hp.fst width)
    have bit := (hp.snd width).toSymbol
    have joined : ValueTime (fun i => w (l i)) (fun i => k (s (l i)))
        (fun i => if i.2.val.2 then (q (s (l i))).σ ((g (s (l i))).t i.2.val.1)
          else (g (s (l i))).t i.2.val.1) := by
      refine bit.cases ?_ ?_
      · refine ((hl.field.conj value).reindex Subtype.val).congr (fun _ => rfl) ?_
        intro i
        simp [ValueTime, Function.comp_def, i.property]
      · refine (value.reindex Subtype.val).congr (fun _ => rfl) ?_
        intro i
        simp [ValueTime, Function.comp_def, i.property]
    refine joined.congr (fun _ => rfl) ?_
    intro i
    simp [l, Function.comp_def, i.2.property, Andreev.Two.Geometry.back]

theorem GeometryTime.backSet (h : GeometryTime x e j f k g) :
    TestTime x k (fun i a => a ∈ (g i).B) := by
  simpa only [Andreev.Two.Geometry.B, Finset.map_eq_image] using
    h.back.imageSet h.backSize h.field.ext.size

#print axioms Andreev.Bit.GeometryTime.back
#print axioms Andreev.Bit.GeometryTime.backSet

end Andreev.Bit
