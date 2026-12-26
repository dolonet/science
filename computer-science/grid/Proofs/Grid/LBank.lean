import Grid.RSpaceBudget
import Grid.ClosedQuotient
import Grid.ClosedOrder

/-! Register allocation for the logspace recognizer. Standalone physical
addresses start at 10. Only the fixed arithmetic macros use lower indices. -/
namespace Grid.LBank
open Closed Code Closed.Register
open Grid.Register (Expr)
open Grid.Register.RSpace (Small allowance need depth)
variable {r b : ℕ}

abbrev File (r : ℕ) := Values (r+10)
abbrev Script (r : ℕ) := Code (r+10)

def reg (i : ℕ) : Fin (r+10) :=
  if h : i < r then ⟨i+10,by omega⟩ else ⟨9,by omega⟩

def Same (b : ℕ) (v u : File r) := ∀ j < b, u (reg j) = v (reg j)

structure Env (b : ℕ) where
  size : ℕ
  packet : ℕ
  slot : ℕ → ℕ
  hs : size < b
  hp : packet < b
  he : ∀ i, slot i < b

def Holds (e : Env b) (s : Grid.Register.Store) (v : File r) : Prop :=
  v (reg e.size) = s.input.length ∧
  v (reg e.packet) = CircuitTape.littleValue s.vector ∧
  ∀ i, v (reg (e.slot i)) = s.slot i

def space (p : Expr) := 6*depth p+2

def Compiles (p : Expr) (e : Env b) (code : Script r) : Prop :=
  ∀ (s : Grid.Register.Store) (m w : ℕ) (v : File r), Small s (need p) m →
    allowance p m < 2^w → Fits v w → Holds e s v →
    ∃ u : File r, Fits u w ∧ Same b v u ∧ u (reg b) = p.eval s ∧
      Changes code (Tape.start s.input) w v [] u

def Compiler : Prop :=
  ∀ (p : Expr) {r b : ℕ} (e : Env b), b+space p ≤ r →
    ∃ code : Script r, Compiles p e code

def atStart (r n : ℕ) : File r := Function.update (fun _ => 0) (reg 0) n

def Boot : Prop :=
  ∀ (r scale : ℕ), 0 < r → 0 < scale → ∃ code : Script r,
    ∀ x : List Bool, let w := scale*(x.length+2).size
    Fits (atStart r x.length) w ∧
      Eval code (Store.start _ x) [] (bank (Tape.start x) w (atStart r x.length))

end Grid.LBank
