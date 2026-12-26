import Grid.ClosedCode

/-! Absolute jumps and a finite read-only instruction table. The machine
state contains the instruction label and tapes only. Emitted bits are
observations. The program and its labels are independent of input length. -/
namespace Grid.Closed

inductive Instruction (r : ℕ)
  | act (op : Atom r) (next : ℕ)
  | jumpIf (test : Test r) (yes no : ℕ)
  deriving Repr

structure State (r : ℕ) where
  pc : ℕ
  store : Store r

namespace Instruction

def next (s : Store r) : Instruction r → State r
  | .act op k => ⟨k,op.next s⟩
  | .jumpIf b k l => ⟨if b.eval s then k else l,s⟩

def output : Instruction r → List Bool
  | .act a _ => a.output
  | .jumpIf _ _ _ => []

def noExtend : Instruction r → Bool
  | .act a _ => a.noExtend
  | .jumpIf _ _ _ => true

theorem next_size (s : Store r) (op : Instruction r) (h : op.noExtend = true) (i : Fin r) :
    ((op.next s).store.work i).size = (s.work i).size := by
  cases op with
  | act => exact Atom.next_size _ _ h _
  | jumpIf => rfl

end Instruction

abbrev Machine (r : ℕ) := List (Instruction r)

namespace Machine

def step (m : Machine r) (s : State r) : Option (List Bool × State r) := do
  let op ← m.get? s.pc
  return (op.output,op.next s.store)

/-- `run` collects public observations only. `step` never keeps them. -/
def run (m : Machine r) : ℕ → State r → Option (List Bool × State r)
  | 0,s => match m.get? s.pc with | none => some ([],s) | some _ => none
  | k+1,s =>
    match m.step s with
    | none => some ([],s)
    | some (a,t) => do
      let (b,u) ← m.run k t
      return (a++b,u)

inductive Path (m : Machine r) : State r → List Bool → State r → Prop
  | nil (s) : Path m s [] s
  | cons {s t u a b} : m.step s = some (a,t) → Path m t b u → Path m s (a++b) u

theorem Path.one {m : Machine r} {s t : State r} {a : List Bool}
    (h : m.step s = some (a,t)) : Path m s a t := by
  simpa only [List.append_nil] using Path.cons h (Path.nil t)

theorem Path.trans {m : Machine r} {s t u : State r} {a b : List Bool}
    (h : Path m s a t) (h₂ : Path m t b u) : Path m s (a++b) u := by
  induction h with
  | nil => exact h₂
  | cons hs _ ih => rw [List.append_assoc]; exact Path.cons hs (ih h₂)

theorem Path.size {m : Machine r} {s t : State r} {x : List Bool}
    (h : Path m s x t) (hn : m.all Instruction.noExtend = true) (i : Fin r) :
    (t.store.work i).size = (s.store.work i).size := by
  induction h with
  | nil => rfl
  | @cons s t u _ _ hs _ ih =>
    cases he : m.get? s.pc with
    | none => simp [step,he] at hs
    | some op =>
      have hi : op ∈ m := List.get?_mem he
      have hn := (List.all_eq_true.mp hn) op hi
      have ht : op.next s.store = t := by simpa [step,he] using congrArg (Option.map Prod.snd) hs
      rw [← ht] at ih
      exact ih.trans (Instruction.next_size s.store op hn i)

theorem Path.run {m : Machine r} {s t : State r} {x : List Bool}
    (h : Path m s x t) (hh : m.get? t.pc = none) : ∃ k, m.run k s = some (x,t) := by
  induction h with
  | nil => exact ⟨0,by simp [Machine.run,hh]⟩
  | cons hs _ ih =>
    obtain ⟨k,hk⟩ := ih hh
    exact ⟨k+1,by simp [Machine.run,hs,hk]⟩

end Machine
end Grid.Closed
