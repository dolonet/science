import ReflectionTime

namespace Andreev.Bit

open Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] {f : ∀ i, Numbering (F i)}
  {r : ∀ i, Reflection (F i)} {o : ∀ i, Option (F i)}

/-- Computing each coefficient commutes with the case split on the chart center. -/
theorem ReflectionTime.change (h : ReflectionTime x f r) (field : FieldTime x f)
    (ho : ValueTime x (fun i => (f i).option) o) :
    ReflectionTime x f (fun i => (r i).change (o i)) := by
  let N := {i // o i = none}
  let S := (i : I) × {z : F i // o i = some z}
  let n (j : N) := j.val
  let s (j : S) := j.1
  have hf : FieldTime (fun j => x (s j)) (fun j => f (s j)) :=
    ⟨field.size.reindex s, field.plus.reindex s, field.times.reindex s⟩
  have ha := h.a.reindex s
  have hb := h.b.reindex s
  have hc := h.c.reindex s
  refine ⟨ho.optionCases ?_ ?_, ho.optionCases ?_ ?_, ho.optionCases ?_ ?_⟩
  · exact (h.a.reindex n).congr (fun _ => rfl)
      (fun j => by simp only [n, j.property, Reflection.change])
  · intro hs
    exact (hf.sub (hf.mul hc hs) ha).congr (fun _ => rfl)
      (fun j => by simp only [s, j.2.property, Reflection.change])
  · exact (h.b.reindex n).congr (fun _ => rfl)
      (fun j => by simp only [n, j.property, Reflection.change])
  · intro _
    exact hc.congr (fun _ => rfl)
      (fun j => by simp only [s, j.2.property, Reflection.change])
  · exact (h.c.reindex n).congr (fun _ => rfl)
      (fun j => by simp only [n, j.property, Reflection.change])
  · intro hs
    have hl := hf.mul (hf.add ha ha) hs
    have hq := hf.mul hc (hf.mul hs hs)
    exact (hf.sub (hf.add hb hl) hq).congr (fun _ => rfl)
      (fun j => by simp only [s, j.2.property, Reflection.change, two_mul, pow_two])

#print axioms Andreev.Bit.ReflectionTime.change

end Andreev.Bit
