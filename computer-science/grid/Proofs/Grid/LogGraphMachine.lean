import Grid.SignedReductions
import Mathlib.Logic.Equiv.Fin

/-! A bounded nondeterministic machine with a read-only input tape and a
separate work tape. A graph edge is a local step or entry to an accept sink. -/
namespace Grid.LogGraph

inductive InputSymbol
  | left | zero | one | right
  deriving DecidableEq

inductive Move
  | left | stay | right
  deriving DecidableEq

structure Instruction (states alphabet : ℕ) where
  state : Fin states
  write : Fin alphabet
  inputMove : Move
  workMove : Move
  deriving DecidableEq

structure Machine (states alphabet : ℕ) where
  initial : Fin states
  blank : Fin alphabet
  accepting : Finset (Fin states)
  transition : Fin states → InputSymbol → Fin alphabet → Finset (Instruction states alphabet)
  factor : ℕ
  factor_pos : 0 < factor

variable {states alphabet n : ℕ}

def inputSymbol (x : Fin n → Bool) (head : Fin (n+2)) : InputSymbol :=
  if hleft : head.val = 0 then .left
  else if hright : head.val = n+1 then .right
  else if x ⟨head.val-1,by omega⟩ then .one else .zero

def headStep {bound : ℕ} (d : Move) (old new : Fin bound) : Prop :=
  match d with
  | .left => new.val+1=old.val
  | .stay => new=old
  | .right => new.val=old.val+1

instance {bound : ℕ} (d : Move) (old new : Fin bound) : Decidable (headStep d old new) := by
  cases d <;> unfold headStep <;> infer_instance

def logWidth (n : ℕ) := (n+2).log2+1

def workSize (M : Machine states alphabet) (n : ℕ) := M.factor*logWidth n

theorem work_pos (M : Machine states alphabet) (n : ℕ) : 0 < workSize M n :=
  Nat.mul_pos M.factor_pos (Nat.succ_pos _)

abbrev Config (M : Machine states alphabet) (n : ℕ) :=
  Fin states × Fin (n+2) × Fin (workSize M n) × (Fin (workSize M n) → Fin alphabet)

namespace Config
variable {M : Machine states alphabet}

def state (c : Config M n) := c.1
def inputHead (c : Config M n) := c.2.1
def workHead (c : Config M n) := c.2.2.1
def tape (c : Config M n) := c.2.2.2
end Config

def start (M : Machine states alphabet) (n : ℕ) : Config M n :=
  (M.initial,0,⟨0,work_pos M n⟩,fun _ => M.blank)

/-- A legal move must keep both heads in range. Only the scanned work
cell is rewritten, and the input word is a read-only parameter. -/
def LocalStep (M : Machine states alphabet) (x : Fin n → Bool)
    (a b : Config M n) : Prop :=
  ∃ ins ∈ M.transition a.state (inputSymbol x a.inputHead) (a.tape a.workHead),
    b.state = ins.state ∧ headStep ins.inputMove a.inputHead b.inputHead ∧
      headStep ins.workMove a.workHead b.workHead ∧
      b.tape = Function.update a.tape a.workHead ins.write

instance (M : Machine states alphabet) (x : Fin n → Bool) (a b : Config M n) :
    Decidable (LocalStep M x a b) := by
  unfold LocalStep
  infer_instance

def Accepts (M : Machine states alphabet) (x : Fin n → Bool) : Prop :=
  ∃ c : Config M n, Relation.ReflTransGen (LocalStep M x) (start M n) c ∧
    c.state ∈ M.accepting

abbrev Node (M : Machine states alphabet) (n : ℕ) := Option (Config M n)

def Edge (M : Machine states alphabet) (x : Fin n → Bool) (a b : Node M n) : Prop :=
  match a, b with
  | some a, some b => LocalStep M x a b
  | some a, none => a.state ∈ M.accepting
  | none, _ => False

instance (M : Machine states alphabet) (x : Fin n → Bool) (a b : Node M n) :
    Decidable (Edge M x a b) := by
  cases a <;> cases b <;> unfold Edge <;> infer_instance

theorem sink_iff_accepts (M : Machine states alphabet) (x : Fin n → Bool) :
    Relation.ReflTransGen (Edge M x) (some (start M n)) none ↔ Accepts M x := by
  let Invariant : Node M n → Prop := fun v =>
    match v with
    | none => Accepts M x
    | some c => Relation.ReflTransGen (LocalStep M x) (start M n) c
  have preserve {a b : Node M n} (ha : Invariant a) (h : Edge M x a b) : Invariant b := by
    cases a with
    | none => exact h.elim
    | some a =>
      cases b with
      | none => exact ⟨a,ha,h⟩
      | some b => exact Relation.ReflTransGen.tail ha h
  constructor
  · have invariant {v : Node M n} (h : Relation.ReflTransGen (Edge M x) (some (start M n)) v) :
        Invariant v := by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ h ih => exact preserve ih h
    exact fun h => invariant h
  · rintro ⟨c,hc,ha⟩
    have hg : Relation.ReflTransGen (Edge M x) (some (start M n)) (some c) := by
      clear ha
      induction hc with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ h ih => exact Relation.ReflTransGen.tail ih h
    exact Relation.ReflTransGen.tail hg ha

end Grid.LogGraph
