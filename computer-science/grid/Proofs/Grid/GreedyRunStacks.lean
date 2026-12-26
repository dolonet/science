import Grid.GreedyRunControlTape

/-! A finite-control program with a fixed number of stacks. Each
instruction performs one stack operation or one input/output action.
The stack machine is an intermediate language of the tape compiler. -/
namespace Grid.GreedyRun.Stacks
open ApproxRun Control
variable {S α : Type} {k : ℕ}

inductive Op (S α : Type) (k : ℕ) where
  | act (next : S) (inputMove : Move) (emit : Option Bool)
  | push (track : Fin k) (value : α) (next : S)
  | pop (track : Fin k) (next : Option α → S)

structure Machine (S α : Type) (k : ℕ) where
  start : S
  halt : S → Bool
  command : S → Mark → Op S α k

structure State (S α : Type) (k : ℕ) where
  control : S
  input : Head
  stack : Fin k → List α
  out : List Bool

def Machine.init (M : Machine S α k) (bits : List Bool) : State S α k :=
  ⟨M.start,Head.readInput bits,fun _ => [],[]⟩

def Machine.step (M : Machine S α k) (s : State S α k) : State S α k :=
  match M.command s.control s.input.cell with
  | .act r mv e => ⟨r,s.input.move mv,s.stack,Config.push e s.out⟩
  | .push j x r => ⟨r,s.input,Function.update s.stack j (x::s.stack j),s.out⟩
  | .pop j r => ⟨r (s.stack j).head?,s.input,Function.update s.stack j (s.stack j).tail,s.out⟩

def Machine.simulate (M : Machine S α k) : ℕ → State S α k → Option (List Bool)
  | 0,s => if M.halt s.control then some s.out.reverse else none
  | n+1,s => if M.halt s.control then some s.out.reverse else M.simulate n (M.step s)

def Bounded (s : State S α k) (cap : ℕ) := ∀ j, (s.stack j).length ≤ cap

theorem bounded_step (M : Machine S α k) {s : State S α k} {cap : ℕ} (H : Bounded s cap) :
    Bounded (M.step s) (cap+1) := by
  intro j
  unfold Machine.step
  split
  · exact (H j).trans (Nat.le_succ _)
  · rename_i i _ _ _
    by_cases he : j = i
    · subst j; simpa [Function.update] using H i
    · simpa [Function.update,he] using (H j).trans (Nat.le_succ _)
  · rename_i i _ _
    by_cases he : j = i
    · subst j
      simp only [Function.update_same]
      rw [List.length_tail]
      have := H i
      omega
    · simpa [Function.update,he] using (H j).trans (Nat.le_succ _)

/-- The front marker is permanent. A blank to its right represents
an unallocated all-empty column. -/
abbrev Cell (α : Type) (k : ℕ) := Unit ⊕ Option (Fin k → Option α)

def anchor : Cell α k := Sum.inl ()
def vacant : Cell α k := Sum.inr none

def slot (a : Cell α k) (i : Fin k) : Option α :=
  match a with
  | .inr (some col) => col i
  | _ => none

def edit (a : Cell α k) (i : Fin k) (x : Option α) : Cell α k :=
  Sum.inr (some (Function.update (slot a) i x))

@[simp] theorem slot_edit_same (a : Cell α k) (i : Fin k) (x : Option α) : slot (edit a i x) i = x := by
  simp [slot,edit]

theorem slot_edit_other (a : Cell α k) (i j : Fin k) (x : Option α) (h : j ≠ i) :
    slot (edit a i x) j = slot a j := by simp [slot,edit,h]

def isAnchor : Cell α k → Bool
  | .inl _ => true
  | _ => false

@[simp] theorem isAnchor_true (a : Cell α k) : isAnchor a = true ↔ a = anchor := by
  rcases a with ⟨⟩|r <;> simp [anchor,isAnchor]

def Packed (stacks : Fin k → List α) (f : ℤ → Cell α k) : Prop :=
  f 0 = anchor ∧ ∀ j : ℕ, f (j+1 : ℤ) ≠ anchor ∧
    ∀ i : Fin k, slot (f (j+1 : ℤ)) i = (stacks i).reverse.get? j

end Grid.GreedyRun.Stacks
