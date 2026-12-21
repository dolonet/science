import AuxDirection
import ReaderTime

namespace Andreev.Bit

open Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X J D R : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (K i)]
  [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {j : ∀ i, Numbering (J i)}
  {q : ∀ i, SquareField (F i) (K i)} {u : ∀ i, X i ↪ Option (F i)}
  {r : ∀ i, J i → Reflection (F i)} {g : ∀ i, Geometry (q i) (u i) (r i)}
  {s : ∀ i, Settings (q i) (X i) (J i)}

theorem GeometryTime.auxDirection (h : GeometryTime x e j f k g) (hs : SettingsTime x j f k s)
    {a : ∀ i, (g i).Aux} (ha : ValueTime x (fun i => auxNumber (j i) (f i) (g i)) a) :
    ValueTime x k (fun i => Sum.elim (fun _ : (g i).Extra => (1 : K i))
      (s i).direction (a i)) := by
  refine ValueTime.sumCases (e := fun i => extraNumber (f i) (g i))
    (f := fun i => backNumber (X i) (j i)) (h.extra.sizeSubtype h.field.base.size) ha ?_ ?_
  · intro _
    let l := fun t : (i : I) × {b : (g i).Extra // a i = Sum.inl b} => t.1
    refine (h.field.ext.one.reindex l).congr (fun _ => rfl) ?_
    intro t
    simp only [l, t.2.property, Sum.elim_inl]
  · intro hb
    let l := fun t : (i : I) × {b : Back (X i) (J i) // a i = Sum.inr b} => t.1
    have d := (h.direction hs).pull l (WordTime.self (fun i => x (l i)))
    refine (d.apply (WordTime.reindex h.field.ext.size l) hb).congr (fun _ => rfl) ?_
    intro t
    simp only [l, t.2.property, Sum.elim_inr]

theorem GeometryTime.auxiliary (h : GeometryTime x e j f k g) (hs : SettingsTime x j f k s)
    (part : ∀ i, D i ⊕ R i ≃ X i) :
    MatrixTime x (fun i => auxNumber (j i) (f i) (g i)) k f
      (fun i a z => ((s i).rows (g i) (part i)).auxiliary a z) := by
  refine MatrixTime.build _ h.auxSize h.field.ext.size h.field.base.size ?_
  intro T B _ y v a z env ha hz
  have t := h.pull v env
  have ht := hs.pull v env
  have dir := t.auxDirection ht ha
  have check := t.field.lineTest ht.beta (fun i => (s (v i)).moved) dir hz
  refine check.congr (fun _ => rfl) ?_
  intro l
  simp only [Settings.rows]
  cases a l <;> rfl

theorem GeometryTime.readings (h : GeometryTime x e j f k g) (hs : SettingsTime x j f k s)
    (part : ∀ i, D i ⊕ R i ≃ X i) :
    MatrixTime x e k (fun i => (f i).prod (f i))
      (fun i a z => ((s i).rows (g i) (part i)).readings a z) := by
  refine MatrixTime.build _ h.xs h.field.ext.size (h.field.base.size.prod h.field.base.size) ?_
  intro T B _ y v a z env ha hz
  exact (h.pull v env).reader (hs.pull v env) ha hz

#print axioms GeometryTime.auxDirection
#print axioms GeometryTime.auxiliary
#print axioms GeometryTime.readings

end Andreev.Bit
