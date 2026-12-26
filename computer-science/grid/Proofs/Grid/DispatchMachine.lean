import Grid.WireTargets

/-! A depth-first evaluation machine. The program and its read-only
input determine a tree. The stack stores only control tags, saved
bits and loop indices. The instruction at a position is obtained by
following that stack from the root. A leaf has its own evaluator. -/
namespace Grid.Physical.Dispatch
open Finset Succinct SuccinctCost Scan
variable {B i j k m : ℕ} {α : Type}

inductive Tree (α : Type) (B : ℕ) where
  | leaf (v : α)
  | flip (p : Tree α B)
  | fork (both : Bool) (p q : Tree α B)
  | many {m : ℕ} (f : Fold) (h : m ≤ B) (p : Fin m → Tree α B)

abbrev Action (α : Type) := α → ReaderStep Bool

def Tree.eval (f : Action α) : Tree α B → ReaderStep Bool
  | .leaf a => f a
  | .flip p => fun s => let t := p.eval f s; (!t.1,t.2)
  | .fork w p q => ReaderStep.join w (p.eval f) (q.eval f)
  | .many a _ p => ReaderStep.loop a (fun j => (p j).eval f) _ le_rfl

def Tree.height : Tree α B → ℕ
  | .leaf _ => 1
  | .flip p => p.height+1
  | .fork _ p q => max p.height q.height+1
  | .many _ _ p => univ.sup (fun j => (p j).height)+1

def Tree.weight : Tree α B → ℕ
  | .leaf _ => 1
  | .flip p => p.weight+1
  | .fork _ p q => 1+p.weight+q.weight
  | .many _ _ p => 1+∑ j, (p j).weight

inductive Mark (B : ℕ) where
  | neg
  | left (w : Bool)
  | right (w a : Bool)
  | tick (w a : Bool) (remaining : Fin B)

abbrev Stack (B : ℕ) := List (Mark B)

def down : Tree α B → Mark B → Option (Tree α B)
  | .flip p, .neg => some p
  | .fork _ p _, .left _ => some p
  | .fork _ _ q, .right .. => some q
  | .many (m:=m) _ _ p, .tick _ _ k =>
    if h : k.val < m then some (p ⟨k.val,h⟩) else none
  | _, _ => none

def locate (root : Tree α B) : Stack B → Option (Tree α B)
  | [] => some root
  | a::t => (locate root t).bind fun p => down p a

inductive Control (B : ℕ) where
  | enter (stack : Stack B)
  | ret (stack : Stack B) (x : Bool)

/-- The stream is on a separate read-only port. -/
abbrev Machine (B : ℕ) := Control B × List Bool

def tick (w a : Bool) (i : ℕ) (h : i < B) (r : Stack B) : Control B :=
  .enter (.tick w a ⟨i,h⟩::r)

def enter (f : Action α) (r : Stack B) (s : List Bool) :
    Tree α B → Machine B
  | .leaf v => let t := f v s; (.ret r t.1,t.2)
  | .flip _ => (.enter (.neg::r),s)
  | .fork w _ _ => (.enter (.left w::r),s)
  | .many (m:=0) a _ _ => (.ret r (ReaderStep.every a),s)
  | .many (m:=i+1) a h _ =>
    (tick (ReaderStep.every a) (ReaderStep.every a) i h r,s)

def resume (x : Bool) : Stack B → Control B
  | [] => .ret [] x
  | .neg :: r => .ret r (!x)
  | .left w :: r => .enter (.right w x :: r)
  | .right w a :: r => .ret r (combine w a x)
  | .tick w a ⟨0,_⟩ :: r => .ret r (combine w a x)
  | .tick w a ⟨i+1,h⟩ :: r => tick w (combine w a x) i (Nat.lt_of_succ_lt h) r

def step (f : Action α) (root : Tree α B) : Machine B → Machine B
  | (.enter r,s) => match locate root r with
    | some p => enter f r s p
    | none => (.ret [] false,s)
  | (.ret r x,s) => (resume x r,s)

def depth : Control B → ℕ
  | .enter r | .ret r _ => r.length

def drive (f : Action α) (root : Tree α B) : ℕ → Machine B → Machine B
  | 0,v => v
  | k+1,v => drive f root k (step f root v)

end Grid.Physical.Dispatch
