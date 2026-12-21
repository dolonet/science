import ReflectionTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] {f : ∀ i, Numbering (F i)}
  {o z : ∀ i, Option (F i)}

/-- Evaluate the chart that moves the chosen origin to infinity. -/
theorem FieldTime.chart (h : FieldTime x f)
    (ho : ValueTime x (fun i => (f i).option) o)
    (hz : ValueTime x (fun i => (f i).option) z) :
    ValueTime x (fun i => (f i).option) (fun i => Andreev.Two.chart (o i) (z i)) := by
  refine ho.optionCases ?_ ?_
  · refine (hz.reindex (fun j : {i // o i = none} => j.val)).congr (fun _ => rfl) ?_
    intro j
    simp only [j.property]
    rfl
  · intro ho'
    let s (j : (i : I) × {a : F i // o i = some a}) := j.1
    have hf : FieldTime (fun j => x (s j)) (fun j => f (s j)) :=
      ⟨h.size.reindex s, h.plus.reindex s, h.times.reindex s⟩
    have hz' : ValueTime (fun j => x (s j)) (fun j => (f (s j)).option)
        (fun j => z (s j)) := hz.reindex s
    refine hz'.optionCases ?_ ?_
    · let t (j : {j // z (s j) = none}) := j.val
      have ht : FieldTime (fun j => x (s (t j))) (fun j => f (s (t j))) :=
        ⟨hf.size.reindex t, hf.plus.reindex t, hf.times.reindex t⟩
      refine (ht.projective ht.zero (ht.sub ht.one (ht.mul (ho'.reindex t) ht.zero))).congr
        (fun _ => rfl) ?_
      intro j
      simp only [s, t, j.val.2.property, j.property]
      rfl
    · intro hzSome
      let t (j : (j : (i : I) × {a : F i // o i = some a}) ×
          {b : F (s j) // z (s j) = some b}) := j.1
      have ht : FieldTime (fun j => x (s (t j))) (fun j => f (s (t j))) :=
        ⟨hf.size.reindex t, hf.plus.reindex t, hf.times.reindex t⟩
      refine (ht.projective ht.one (ht.sub hzSome (ht.mul (ho'.reindex t) ht.one))).congr
        (fun _ => rfl) ?_
      intro j
      simp only [s, t, j.1.2.property, j.2.property]
      rfl

#print axioms Andreev.Bit.FieldTime.chart

end Andreev.Bit
