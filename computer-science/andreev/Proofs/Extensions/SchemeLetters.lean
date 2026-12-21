import SchemeTime

namespace Andreev.Bit

open DG285.Plane

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} {f : ∀ i, Numbering (F i)} {s : I → ℕ} {u : ∀ i, Scheme (F i) (s i)}

theorem ValueTime.boolean {g : ∀ i, Bool → F i} {b : I → Bool}
    (values : ∀ v, ValueTime x f (fun i => g i v)) (flag : WordTime x (fun i => [b i])) :
    ValueTime x f (fun i => g i (b i)) := by
  refine WordTime.congr (ValueTime.cond flag (values true) (values false)) (fun _ => rfl) ?_
  intro i
  cases h : b i <;> simp [h]

theorem SchemeTime.bitValue (h : SchemeTime x f u) {b : I → Bool}
    (flag : WordTime x (fun i => [b i])) :
    ValueTime x f (fun i => (u i).bit (b i)) :=
  ValueTime.boolean (g := fun i v => (u i).bit v) h.bit flag

theorem SchemeTime.recordValue (h : SchemeTime x f u) {r : I → DG285.Grid.Record}
    (l : WordTime x (fun i => [(r i).left])) (a : WordTime x (fun i => [(r i).right]))
    (b : WordTime x (fun i => [(r i).result])) :
    ValueTime x f (fun i => (u i).enc (r i)) := by
  refine ValueTime.boolean (g := fun i v => (u i).enc ⟨v,(r i).right,(r i).result⟩) ?_ l
  intro v
  refine ValueTime.boolean (g := fun i w => (u i).enc ⟨v,w,(r i).result⟩) ?_ a
  intro w
  exact ValueTime.boolean (g := fun i e => (u i).enc ⟨v,w,e⟩) (fun e => h.record ⟨v,w,e⟩) b

#print axioms ValueTime.boolean
#print axioms SchemeTime.bitValue
#print axioms SchemeTime.recordValue

end Andreev.Bit
