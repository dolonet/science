import Grid.FiniteLowerBlocks

/-! The input head moves to the first blank after the given bits.
Reading backwards will put the first symbol at the top of a stack. -/
namespace Grid.FiniteLower.Port
open ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Op Trace State Machine)
variable {k : ℕ}

def blank (k : ℕ) : Memory k := fun _ => []

def loaded (i : Fin k) (s : List Symbol) : Memory k :=
  Function.update (blank k) i s

@[simp] theorem loaded_here (i : Fin k) (s : List Symbol) : loaded i s i = s :=
  Function.update_same ..

@[simp] theorem loaded_empty (i : Fin k) : loaded i [] = blank k :=
  Function.update_eq_self i (blank k)

@[simp] theorem loaded_update (i : Fin k) (s t : List Symbol) :
    Function.update (loaded i s) i t = loaded i t :=
  by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [loaded,Function.update_noteq h]

def seek (k : ℕ) : Block k Unit :=
  ⟨Unit,inferInstance,(),fun _ a =>
    match a with
    | .blank => .act (.inr ()) .stay none
    | _ => .act (.inl ()) .right none⟩

def position (l : List Mark) (xs : List Bool) : Head :=
  ⟨l,(xs.map Mark.bit).headD .blank,(xs.map Mark.bit).tail⟩

theorem seek_steps (l : List Mark) (xs : List Bool) :
    (seek k).Run (xs.length+1) ⟨position l xs,blank k,[]⟩ ()
      ⟨⟨(xs.map Mark.bit).reverse ++ l,.blank,[]⟩,blank k,[]⟩ := by
  induction xs generalizing l with
  | nil => exact Trace.single rfl
  | cons a xs ih =>
    rw [List.length_cons,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    cases a <;> exact Trace.cons rfl (ih _)

def endHead (xs : List Bool) : Head := ⟨(xs.map Mark.bit).reverse,.blank,[]⟩

theorem seek_run (xs : List Bool) :
    (seek k).Run (xs.length+1) ⟨Head.readInput xs,blank k,[]⟩ ()
      ⟨endHead xs,blank k,[]⟩ := by
  have he : Head.readInput xs = position [] xs := by cases xs <;> rfl
  rw [he]
  simpa only [List.append_nil,endHead] using seek_steps (k:=k) [] xs

end Grid.FiniteLower.Port
