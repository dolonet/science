import Grid.FiniteLowerBranch
import Grid.FiniteLowerUncons

/-! The data operation for one list-loop visit. A nonempty tail writes
one updated work value and sets the continuation bit. An empty tail
selects the current accumulator. -/
namespace Grid.FiniteLower
open FiniteProgram
variable {α β γ : Type} [Data α] [Data β] [Data γ]

abbrev FoldInput (α β γ : Type) := α × List β × γ

def foldVisit (f : α × β × γ → γ) (data : FoldInput α β γ) :
    Bool × FoldInput α β γ × γ :=
  match data.2.1 with
  | [] => (false,data,data.2.2)
  | x::xs => (true,(data.1,xs,f (data.1,x,data.2.2)),data.2.2)

private def stepData (f : α × β × γ → γ) (data : FoldInput α β γ × (β × List β)) :
    Bool × FoldInput α β γ × γ :=
  let (state,item) := data
  (true,(state.1,item.2,f (state.1,item.1,state.2.2)),state.2.2)

private def stopData (data : FoldInput α β γ) : Bool × FoldInput α β γ × γ :=
  (false,data,data.2.2)

private theorem stepData_impl {f : α × β × γ → γ} (p : Implementation f) :
    Nonempty (Implementation (stepData f)) := by
  let st : Implementation (fun z : FoldInput α β γ × (β × List β) => z.1) := Implementation.left
  let it : Implementation (fun z : FoldInput α β γ × (β × List β) => z.2) := Implementation.right
  let c := st.sequence (Implementation.left (α:=α) (β:=List β × γ))
  let s := st.sequence (Implementation.right (α:=α) (β:=List β × γ))
    |>.sequence (Implementation.right (α:=List β) (β:=γ))
  let x := it.sequence (Implementation.left (α:=β) (β:=List β))
  let xs := it.sequence (Implementation.right (α:=β) (β:=List β))
  obtain ⟨xs₀⟩ := x.pair s
  obtain ⟨arg⟩ := c.pair xs₀
  let state := arg.sequence p
  obtain ⟨xs₁⟩ := xs.pair state
  obtain ⟨data⟩ := c.pair xs₁
  obtain ⟨body⟩ := data.pair s
  obtain ⟨r⟩ := (Implementation.constant (α:=FoldInput α β γ × (β × List β)) true).pair body
  exact ⟨r⟩

private theorem stopData_impl : Nonempty (Implementation (stopData (α:=α) (β:=β) (γ:=γ))) := by
  let s := (Implementation.right (α:=α) (β:=List β × γ)).sequence (Implementation.right (α:=List β) (β:=γ))
  obtain ⟨p⟩ := (Implementation.ident (α:=FoldInput α β γ)).pair s
  exact (Implementation.constant (α:=FoldInput α β γ) false).pair p

theorem foldVisit_impl {f : α × β × γ → γ} (p : Implementation f) :
    Nonempty (Implementation (foldVisit f)) := by
  obtain ⟨P⟩ := stepData_impl p
  obtain ⟨Q⟩ := stopData_impl (α:=α) (β:=β) (γ:=γ)
  obtain ⟨S⟩ := P.applyOptional Q
  let list := (Implementation.right (α:=α) (β:=List β × γ)).sequence (Implementation.left (α:=List β) (β:=γ))
  obtain ⟨view⟩ := (Implementation.ident (α:=FoldInput α β γ)).pair (list.sequence (Implementation.uncons (α:=β)))
  let V := view.sequence S
  exact ⟨V.congr (by rintro ⟨c,_|⟨x,xs⟩,s⟩ <;> rfl)⟩

end Grid.FiniteLower
