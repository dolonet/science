import Grid.LBankCompiler
import Grid.RSpacePathDemand
import Grid.RSpaceChoice

/-! A path recognizer has one persistent witness budget in register
one. Preserving an arbitrary unread tail after exhaustion is essential
when reconstructing the choices of an arbitrary physical run. -/
namespace Grid.LPath
open Closed Closed.Register LBank
open Grid.Register (Expr Procedure)
open Grid.Register.RSpace
open BudgetRun
open Scan (Engine)
variable {r b : ℕ}

abbrev Stream := List Bool
abbrev Prog (r : ℕ) := Choice.Script (r+10)
abbrev budget (r : ℕ) := reg (r:=r) 1

structure Safe (e : Env b) : Prop where
  room : 1 < b
  size : e.size ≠ 1
  packet : e.packet ≠ 1
  slot : ∀ i, e.slot i ≠ 1

def SmallAll (s : Grid.Register.Store) (m : ℕ) :=
  s.input.length ≤ m ∧ s.vector.length ≤ m ∧ ∀ i, s.slot i ≤ m

def Keeps (b : ℕ) (v u : File r) :=
  ∀ j < b, j ≠ 1 → u (reg j) = v (reg j)

def Effects (b : ℕ) (v u : File r) (x y : Stream) :=
  Keeps b v u ∧ u (budget r) = v (budget r) - (x.length - y.length)

def Tracks (p : Procedure .path) (e : Env b) (A : ℕ → ℕ) (code : Prog r) :=
  ∀ (s : Grid.Register.Store) (m w : ℕ) (v : File r) (x tail : Stream),
    SmallAll s m → A m < 2^w → Fits v w → Holds e s v →
    x.length ≤ v (budget r) → (tail = [] ∨ x.length = v (budget r)) →
    ∃ u : File r, Fits u w ∧ Effects b v u x (p.eval s x).2 ∧
      u (reg b) = (p.eval s x).1.toNat ∧
      Choice.Eval code (bank (.start s.input) w v) (x ++ tail)
        (bank (.start s.input) w u) ((p.eval s x).2 ++ tail)

def Built (p : Procedure .path) : Prop :=
  ∃ (k : ℕ) (A : ℕ → ℕ), HasBound (fun m _ => A m) ∧
    ∀ {r b : ℕ} (e : Env b), Safe e → b+k ≤ r → ∃ code : Prog r, Tracks p e A code

def Paths : Prop :=
  ∀ n pad ruler cap a body accept, Built (.path n pad ruler cap a body accept)

end Grid.LPath
