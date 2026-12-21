import BackTime
import ExtraTime

namespace Andreev.Bit

open Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X J : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {j : ∀ i, Numbering (J i)}
  {q : ∀ i, SquareField (F i) (K i)} {u : ∀ i, X i ↪ Option (F i)}
  {r : ∀ i, J i → Reflection (F i)} {g : ∀ i, Geometry (q i) (u i) (r i)}

theorem GeometryTime.extraValue (h : GeometryTime x e j f k g)
    {b : ∀ i, (g i).Extra} (hb : ValueTime x (fun i => extraNumber (f i) (g i)) b) :
    ValueTime x k (fun i => algebraMap (F i) (K i) (b i).val) :=
  h.field.lift (h.extra.subtypeVal h.field.base.size (v := b) hb)

theorem GeometryTime.auxAddress (h : GeometryTime x e j f k g) :
    MapTime x (fun i => auxNumber (j i) (f i) (g i)) k
      (fun i a => ((g i).address (.inr a)).val) := by
  refine MapTime.build _ h.auxSize h.field.ext.size ?_
  intro T B _ y s a env ha
  have ht := h.pull s env
  refine ValueTime.sumCases (e := fun t => extraNumber (f (s t)) (g (s t)))
    (f := fun t => backNumber (X (s t)) (j (s t))) (ht.extra.sizeSubtype ht.field.base.size) ha ?_ ?_
  · intro hb
    let l := fun i : (t : T) × {b : (g (s t)).Extra // a t = Sum.inl b} => i.1
    have hl := h.pull (s ∘ l) (env.reindex l)
    have val := hl.extraValue hb
    refine val.congr (fun _ => rfl) ?_
    intro i
    simp only [l, Function.comp_def, i.2.property, Geometry.addr_extra]
  · intro hb
    let l := fun i : (t : T) × {b : Back (X (s t)) (J (s t)) // a t = Sum.inr b} => i.1
    have hl := h.pull (s ∘ l) (env.reindex l)
    refine (hl.back.apply hl.field.ext.size hb).congr (fun _ => rfl) ?_
    intro i
    simp only [l, Function.comp_def, i.2.property, Geometry.addr_back]

theorem GeometryTime.address (h : GeometryTime x e j f k g) :
    MapTime x (fun i => (e i).sum (auxNumber (j i) (f i) (g i))) k
      (fun i a => ((g i).address a).val) := by
  refine MapTime.build _ (h.xs.sum h.auxSize) h.field.ext.size ?_
  intro T B _ y s a env ha
  refine ValueTime.sumCases (h.xs.pull s env) ha ?_ ?_
  · intro hb
    let l := fun i : (t : T) × {b : X (s t) // a t = Sum.inl b} => i.1
    have hl := h.pull (s ∘ l) (env.reindex l)
    refine (hl.field.lift (hl.chart.site.apply hl.field.base.size hb)).congr (fun _ => rfl) ?_
    intro i
    simp only [l, Function.comp_def, i.2.property, Geometry.addr_site]
  · intro hb
    let l := fun i : (t : T) × {b : (g (s t)).Aux // a t = Sum.inr b} => i.1
    have hl := h.pull (s ∘ l) (env.reindex l)
    refine (hl.auxAddress.apply hl.field.ext.size hb).congr (fun _ => rfl) ?_
    intro i
    simp only [l, Function.comp_def, i.2.property]

#print axioms GeometryTime.auxAddress
#print axioms GeometryTime.address

end Andreev.Bit
