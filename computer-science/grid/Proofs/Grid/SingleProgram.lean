import Grid.SingleSegment

/-! A one-tape program. States 0 through 4 initialize the tape and
guess a string. State 5 is the absorbing accepting state. A unit
choice that always stops gives a deterministic empty witness. -/
namespace Grid.SingleTape
open Complexity.CookTableau
open GreedyRun.Control (FiniteCode)
variable {q a r : ℕ}

open FiniteLower ApproxRun GreedyRun
open GreedyRun.Stacks (Cell anchor vacant slot edit)
variable {k : ℕ}

variable {A : Type} (P : Block (k+2) Bool) (pick : A → Option Bool)

abbrev Stage := Stacks.Phase (P.Label ⊕ Bool)
abbrev Label := Fin 6 ⊕ Stage P
abbrev Point := Snapshot (Label P) (Letter k)

def motion : Move → Motion
  | .left => .left
  | .right => .right
  | .stay => .stay

theorem offset (mv : Move) : (motion mv).delta = Virtual.offset mv := by cases mv <;> rfl

def yes : Stage P → Bool
  | some (_, .inr true) => true
  | _ => false

def normal (q : Stage P) (v : Letter k) : Rule (Label P) (Letter k) :=
  let m := Stacks.tapeMachine P.machine
  if m.halt q then ⟨if yes P q then .inl 5 else .inr q,v,.stay⟩
  else
    let cmd := m.command q .blank v
    ⟨.inr cmd.next,cmd.symbol,motion cmd.workMove⟩

def command : Label P → Letter k → A → Rule (Label P) (Letter k)
  | .inr q,v,_ => normal P q v
  | .inl t,v,a => match t.val with
    | 0 => ⟨.inl 1,v,.left⟩
    | 1 => ⟨.inl 2,anchor,.right⟩
    | 2 => if (Stacks.slot v 1).isSome then ⟨.inl 2,v,.right⟩
      else ⟨.inl 3,ink .openTree,.right⟩
    | 3 => match pick a with
      | none => ⟨.inl 4,v,.left⟩
      | some b => ⟨.inl 3,glyph b,.right⟩
    | 4 => if Stacks.isAnchor v then ⟨.inr (Stacks.ready P.machine.start),v,.stay⟩
      else ⟨.inl 4,v,.left⟩
    | _ => ⟨.inl 5,v,.stay⟩

def program : System (Label P) (Letter k) A :=
  ⟨.inl 0,vacant,.inl 5,command P pick⟩

theorem paused (a : A) (v : Letter k) :
    (program P pick).run (program P pick).accept v a = ⟨(program P pick).accept,v,.stay⟩ := rfl

theorem keep (f : ℤ → Letter k) (p : ℤ) : Control.assign f p (f p) = f := by
  funext j
  by_cases h : j = p <;> simp [Control.assign,h]

end Grid.SingleTape
