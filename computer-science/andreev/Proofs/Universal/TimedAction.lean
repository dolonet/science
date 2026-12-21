import ReflectionTime

namespace Andreev.Bit

open Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] {f : ∀ i, Numbering (F i)}
  {r : ∀ i, Reflection (F i)}

private theorem ReflectionTime.project (h : ReflectionTime x f r)
    (field : FieldTime x f) {u v : ∀ i, F i}
    (hu : ValueTime x f u) (hv : ValueTime x f v) :
    ValueTime x (fun i => (f i).option) (fun i =>
      projectivePoint ((r i).a * u i + (r i).b * v i) ((r i).c * u i - (r i).a * v i)) :=
  field.projective (field.add (field.mul h.a hu) (field.mul h.b hv))
    (field.sub (field.mul h.c hu) (field.mul h.a hv))

theorem ReflectionTime.act (h : ReflectionTime x f r) (field : FieldTime x f)
    {z : ∀ i, Option (F i)} (hz : ValueTime x (fun i => (f i).option) z) :
    ValueTime x (fun i => (f i).option) (fun i => (r i).act (z i)) := by
  refine hz.optionCases ?_ ?_
  · let s (j : {i // z i = none}) := j.val
    exact ((h.project field field.one field.zero).reindex s).congr (fun _ => rfl)
      (fun j => by simp only [s, j.property]; rfl)
  · intro hs
    let s (j : (i : I) × {a : F i // z i = some a}) := j.1
    have hf : FieldTime (fun j => x (s j)) (fun j => f (s j)) :=
      ⟨field.size.reindex s, field.plus.reindex s, field.times.reindex s⟩
    have hr : ReflectionTime (fun j => x (s j)) (fun j => f (s j)) (fun j => r (s j)) :=
      ⟨h.a.reindex s, h.b.reindex s, h.c.reindex s⟩
    exact (hr.project hf hs hf.one).congr (fun _ => rfl)
      (fun j => by simp only [s, j.2.property]; rfl)

#print axioms Andreev.Bit.ReflectionTime.act

end Andreev.Bit
