import Grid.TrackGraphProgram
import Grid.GreedyRunControl

/-! The finite product alphabet has one digit and one head marker per
track. A single physical work head gathers the scanned symbols before
selecting an instruction. Only that instruction may make a choice. -/
namespace Grid.TrackGraph

open Closed
open LogGraph (InputSymbol Move)

abbrev Letter (r : ℕ) := Bool × (Fin r → Option Bool) × (Fin r → Bool)

namespace Letter
variable {r : ℕ}

def blank : Letter r := (false,fun _ => none,fun _ => false)
def first : Letter r := (true,fun _ => none,fun _ => true)

def digit (a : Letter r) (i : Fin r) (b : Bool) : Letter r :=
  (a.1,Function.update a.2.1 i (some b),a.2.2)

def mark (a : Letter r) (i : Fin r) (b : Bool) : Letter r :=
  (a.1,a.2.1,Function.update a.2.2 i b)

end Letter

abbrev Seen := Bool × Option Bool
abbrev Saved (r : ℕ) := Fin r → Option Seen

def showSymbol : Seen → Closed.Symbol
  | (first,none) => .vacant first
  | (first,some b) => .digit first b

def see (first : Bool) : InputSymbol → Seen
  | .zero => (first,some false)
  | .one => (first,some true)
  | _ => (first,none)

def collect {r : ℕ} (a : Letter r) (v : Saved r) : Saved r :=
  fun i => if a.2.2 i then some (a.1,a.2.1 i) else v i

def filled {r : ℕ} (v : Saved r) : Bool := decide (∀ i, (v i).isSome = true)

def observed {r : ℕ} (x : Seen) (v : Saved r) : Head r → Closed.Symbol
  | .input => showSymbol x
  | .work i => showSymbol ((v i).getD (true,none))

inductive Control (r q : ℕ)
  | boot
  | ready (k : Fin q)
  | look (k : Fin q)
  | beginScan (k : Fin q) (first : Bool)
  | scan (k : Fin q) (input : Seen) (saved : Saved r)
  | returnRead (k : Fin q) (input : Seen) (saved : Saved r)
  | choose (k : Fin q) (input : Seen) (saved : Saved r)
  | seekWrite (k : Fin q) (track : Fin r) (bit : Bool)
  | seekMove (k : Fin q) (track : Fin r) (right : Bool)
  | place (k : Fin q) (track : Fin r)
  | returnReady (k : Fin q)
  deriving DecidableEq

namespace Control
open GreedyRun.Control (FiniteCode)

abbrev Shape (r q : ℕ) :=
    Unit ⊕
    Fin q ⊕
    Fin q ⊕
    (Fin q × Bool) ⊕
    (Fin q × Seen × Saved r) ⊕
    (Fin q × Seen × Saved r) ⊕
    (Fin q × Seen × Saved r) ⊕
    (Fin q × Fin r × Bool) ⊕
    (Fin q × Fin r × Bool) ⊕
    (Fin q × Fin r) ⊕
    Fin q

def shape {r q : ℕ} : Control r q ≃ Shape r q where
  toFun
    | .boot => .inl ()
    | .ready k => .inr (.inl k)
    | .look k => .inr (.inr (.inl k))
    | .beginScan k first => .inr (.inr (.inr (.inl (k,first))))
    | .scan k x v => .inr (.inr (.inr (.inr (.inl (k,x,v)))))
    | .returnRead k x v => .inr (.inr (.inr (.inr (.inr (.inl (k,x,v))))))
    | .choose k x v => .inr (.inr (.inr (.inr (.inr (.inr (.inl (k,x,v)))))))
    | .seekWrite k i b => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k,i,b))))))))
    | .seekMove k i b => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k,i,b)))))))))
    | .place k i => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k,i))))))))))
    | .returnReady k => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (k))))))))))
  invFun
    | .inl () => .boot
    | .inr (.inl k) => .ready k
    | .inr (.inr (.inl k)) => .look k
    | .inr (.inr (.inr (.inl (k,first)))) => .beginScan k first
    | .inr (.inr (.inr (.inr (.inl (k,x,v))))) => .scan k x v
    | .inr (.inr (.inr (.inr (.inr (.inl (k,x,v)))))) => .returnRead k x v
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (k,x,v))))))) => .choose k x v
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k,i,b)))))))) => .seekWrite k i b
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k,i,b))))))))) => .seekMove k i b
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k,i)))))))))) => .place k i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (k)))))))))) => .returnReady k
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (a | k | k | p | p | p | p | p | p | p | k) <;> rfl

instance (r q : ℕ) : FiniteCode (Control r q) :=
  ⟨_,shape.trans (FiniteCode.code (α:=Shape r q))⟩

end Control

structure Action (r q : ℕ) where
  next : Control r q
  write : Letter r
  inputMove : Move := .stay
  workMove : Move := .stay
  deriving DecidableEq

def closedSide (right : Bool) : Side := if right then .right else .left

def motion (right : Bool) : Move := if right then .right else .left

def goes (seen : Symbol) (d : Side) : Bool :=
  !(match d with | .left => seen.first | .right => seen.endmark)

def dispatch {r q : ℕ} (read : Head r → Symbol) (a : Letter r)
    (c : LocalCommand r q) : Action r q :=
  match c.effect with
  | .stay => ⟨.ready c.next,a,.stay,.stay⟩
  | .move .input d =>
    ⟨.ready c.next,a,(if goes (read .input) d then motion (match d with | .left => false | .right => true) else .stay),.stay⟩
  | .move (.work i) d =>
    ⟨if goes (read (.work i)) d then .seekMove c.next i (match d with | .left => false | .right => true)
      else .ready c.next,a,.stay,.stay⟩
  | .write i b => ⟨.seekWrite c.next i b,a,.stay,.stay⟩

variable {r q choices : ℕ}

def fixed (P : Program r q choices) (pc : Control r q) (x : InputSymbol)
    (a : Letter r) : Option (Action r q) :=
  match pc with
  | .boot => some ⟨.ready P.start,Letter.first,.right,.stay⟩
  | .ready k => some ⟨.look k,a,.left,.stay⟩
  | .look k => some ⟨.beginScan k (decide (x = .left)),a,.right,.stay⟩
  | .beginScan k first => some ⟨.scan k (see first x) (fun _ => none),a,.stay,.stay⟩
  | .scan k input v =>
    let next := collect a v
    if filled next then some ⟨.returnRead k input next,a,.stay,.stay⟩
    else some ⟨.scan k input next,a,.stay,.right⟩
  | .returnRead k input v =>
    if a.1 then some ⟨.choose k input v,a,.stay,.stay⟩ else some ⟨pc,a,.stay,.left⟩
  | .choose _ _ _ => none
  | .seekWrite k i b =>
    if a.2.2 i then some ⟨.returnReady k,a.digit i b,.stay,.stay⟩ else some ⟨pc,a,.stay,.right⟩
  | .seekMove k i right =>
    if a.2.2 i then some ⟨.place k i,a.mark i false,.stay,motion right⟩
    else some ⟨pc,a,.stay,.right⟩
  | .place k i => some ⟨.returnReady k,a.mark i true,.stay,.stay⟩
  | .returnReady k =>
    if a.1 then some ⟨.ready k,a,.stay,.stay⟩ else some ⟨pc,a,.stay,.left⟩

def micro (P : Program r q choices) (pc : Control r q) (x : InputSymbol)
    (a : Letter r) (c : Option (Fin choices)) : Option (Action r q) :=
  match c with
  | none => fixed P pc x a
  | some i => match pc with
    | .choose k input v => (P.transition k (observed input v) i).map (dispatch (observed input v) a)
    | _ => none

def accepting (P : Program r q choices) : Control r q → Prop
  | .ready k => k ∈ P.accepting
  | _ => False

instance (P : Program r q choices) (p : Control r q) : Decidable (accepting P p) := by
  cases p <;> unfold accepting <;> infer_instance

end Grid.TrackGraph
