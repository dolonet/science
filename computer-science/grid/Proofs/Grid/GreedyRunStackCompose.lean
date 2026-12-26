import Grid.GreedyRunStackRun

/-! Combining finite stages changes only their labels. Every primitive
stack, input, and output effect is preserved by relabeling. -/
namespace Grid.GreedyRun.Stacks
open ApproxRun Control
variable {S T α : Type} {k : ℕ}

def Op.map (g : S → T) : Op S α k → Op T α k
  | .act q mv out => .act (g q) mv out
  | .push j x q => .push j x (g q)
  | .pop j q => .pop j (g ∘ q)

def State.map (g : S → T) (s : State S α k) : State T α k :=
  ⟨g s.control,s.input,s.stack,s.out⟩

theorem State.step_map (M : Machine S α k) (N : Machine T α k) (g : S → T)
    (s : State S α k) (h : N.command (g s.control) s.input.cell = (M.command s.control s.input.cell).map g) :
    N.step (s.map g) = (M.step s).map g := by
  unfold Machine.step State.map
  dsimp only
  rw [h]
  cases M.command s.control s.input.cell <;> rfl

theorem Trace.map {M : Machine S α k} (N : Machine T α k) (g : S → T)
    (h : ∀ q a, M.halt q = false → N.halt (g q) = false ∧ N.command (g q) a = (M.command q a).map g)
    {n : ℕ} {s t : State S α k} (e : Trace M n s t) : Trace N n (s.map g) (t.map g) := by
  induction e with
  | nil => exact .nil _
  | @cons n src dst hs _ ih =>
    obtain ⟨hf,he⟩ := h src.control src.input.cell hs
    refine .cons (s := src.map g) hf ?_
    rwa [State.step_map M N g src he]

def remember (u : Fin k → List α) (j : Fin k) (v : List α) := Function.update u j v

@[simp] theorem remember_same (u : Fin k → List α) (j : Fin k) (v : List α) :
    remember u j v j = v := Function.update_same ..

theorem remember_other (u : Fin k → List α) {j l : Fin k} (v : List α) (h : l ≠ j) :
    remember u j v l = u l := Function.update_noteq h ..

end Grid.GreedyRun.Stacks
