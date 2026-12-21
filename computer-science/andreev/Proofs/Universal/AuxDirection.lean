import SettingsTime

namespace Andreev.Bit

open Andreev.Two

variable {I : Type*} {A : Type} {x : I → List A}
  {F K X J : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (K i)]
  [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {j : ∀ i, Numbering (J i)}
  {q : ∀ i, SquareField (F i) (K i)} {u : ∀ i, X i ↪ Option (F i)}
  {r : ∀ i, J i → Reflection (F i)} {g : ∀ i, Geometry (q i) (u i) (r i)}
  {s : ∀ i, Settings (q i) (X i) (J i)}

variable [Fintype A]

theorem GeometryTime.direction (h : GeometryTime x e j f k g) (hs : SettingsTime x j f k s) :
    MapTime x (fun i => backNumber (X i) (j i)) k (fun i => (s i).direction) := by
  refine MapTime.build _ h.backSize h.field.ext.size ?_
  intro M C _ w index a env ha
  refine ValueTime.sumCases (h.xs.batch.pull index env) ha ?_ ?_
  · intro hv
    let l := fun i : (m : M) × {b : Batch (X (index m)) // a m = Sum.inl b} => i.1
    have field := h.field.pull (index ∘ l) (env.reindex l)
    have settings := hs.pull (index ∘ l) (env.reindex l)
    have shift := field.lift (settings.rational.apply field.base.size hv)
    refine (field.ext.add settings.beta shift).congr (fun _ => rfl) ?_
    intro i
    simp [l, Function.comp_def, i.2.property, Settings.direction]
  · intro hp
    let l := fun i : (m : M) × {b : (J (index m) × Batch (X (index m))) × Bool //
      a m = Sum.inr b} => i.1
    have field := h.field.pull (index ∘ l) (env.reindex l)
    have settings := hs.pull (index ∘ l) (env.reindex l)
    have width := WordTime.fixed (fun i => w (l i)) (marks 2)
    have pair := hp.fst width
    have bit := (hp.snd width).toSymbol
    have dir := settings.dir.apply field.ext.size pair
    have weight := field.lift (settings.weight.apply field.base.size pair)
    have shift := field.ext.add (field.conj settings.beta) weight
    have conjugate := field.conj (field.ext.mul dir shift)
    have joined : ValueTime (fun i => w (l i)) (fun i => k (index (l i)))
        (fun i => (s (index (l i))).direction (Sum.inr i.2.val)) := by
      refine bit.cases ?_ ?_
      · refine (conjugate.reindex Subtype.val).congr (fun _ => rfl) ?_
        intro i
        have split : i.val.2.val = (i.val.2.val.1, true) := Prod.ext rfl i.property
        exact congrArg
          (fun row => marks ((k (index (l i.val))).rank
            ((s (index (l i.val))).direction (Sum.inr row))).val)
          split.symm
      · refine (dir.reindex Subtype.val).congr (fun _ => rfl) ?_
        intro i
        have split : i.val.2.val = (i.val.2.val.1, false) := Prod.ext rfl i.property
        exact congrArg
          (fun row => marks ((k (index (l i.val))).rank
            ((s (index (l i.val))).direction (Sum.inr row))).val)
          split.symm
    refine joined.congr (fun _ => rfl) ?_
    intro i
    simp [l, Function.comp_def, i.2.property]

#print axioms Andreev.Bit.GeometryTime.direction

end Andreev.Bit
