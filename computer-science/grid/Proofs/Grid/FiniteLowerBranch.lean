import Grid.FiniteLowerPair
import Grid.FiniteLowerSequence
import Grid.FiniteLowerOption

/-! Conditional calls evaluate two pure branches and select the
designated answer. Evaluating both safe branches incurs a fixed
polynomial overhead and simplifies the common call layout. -/
namespace Grid.FiniteLower
open FiniteProgram
variable {α β γ : Type} [Data α] [Data β] [Data γ]

theorem Implementation.choose {f : α → Bool} {g h : α → β}
    (p : Implementation f) (q : Implementation g) (r : Implementation h) :
    Nonempty (Implementation (fun x => if f x then g x else h x)) := by
  obtain ⟨branches⟩ := q.pair r
  obtain ⟨all⟩ := p.pair branches
  exact ⟨all.sequence Implementation.select⟩

theorem Implementation.applyOptional {r : α × β → γ} {s : α → γ}
    (present : Implementation r) (absent : Implementation s) :
    Nonempty (Implementation (fun z : α × Option β => match z.2 with
      | none => s z.1
      | some x => r (z.1,x))) := by
  let left : Implementation (fun z : α × Option β => z.1) := Implementation.left
  let right : Implementation (fun z : α × Option β => z.2) := Implementation.right
  let option := right.sequence (Implementation.optionInfo (α:=β))
  let flag := option.sequence (Implementation.left (α:=Bool) (β:=β))
  let item := option.sequence (Implementation.right (α:=Bool) (β:=β))
  obtain ⟨pair⟩ := left.pair item
  obtain ⟨P⟩ := flag.choose (pair.sequence present) (left.sequence absent)
  exact ⟨P.congr (by rintro ⟨c,_|x⟩ <;> rfl)⟩

end Grid.FiniteLower
