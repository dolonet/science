import Grid.LPathFlag

/-! The path call lays out five input words and reserves five packet
words. The witness budget and environment stay below the result slot. -/
namespace Grid.LPath
open Closed Closed.Register LBank
open Grid.Register (Expr Procedure)
open Grid.Register.RSpace
open BudgetRun
open Scan (Engine)
variable {r b : ℕ}
open Physical (ReaderStep combine)
variable {v u t : File r} {x y z tail : Stream} {e : Env b}

open Grid.Register (Op)

def rulerWord (ruler : Expr) := Expr.op .plus (.digits ruler) (.lit 2)

def preSpace (n pad ruler cap a : Expr) : ℕ :=
  11 + space n + space pad + space (rulerWord ruler) + space cap + space a

def preBound (n pad ruler cap a : Expr) (m : ℕ) :=
  allowance n m + allowance pad m + allowance (rulerWord ruler) m + allowance cap m + allowance a m

def Prepares : Prop :=
  ∀ (n pad ruler cap a : Expr) {r b : ℕ} (e : Env b), b+preSpace n pad ruler cap a ≤ r →
    ∃ c : LBank.Script r, ∀ (s : Grid.Register.Store) (m w : ℕ) (v : File r),
      SmallAll s m → preBound n pad ruler cap a m < 2^w → Fits v w → Holds e s v →
      ∃ u : File r, Fits u w ∧ Same (b+1) v u ∧
        u (reg (b+1)) = n.eval s ∧ u (reg (b+2)) = pad.eval s ∧
        u (reg (b+3)) = CircuitRun.binarySize (ruler.eval s)+2 ∧
        u (reg (b+4)) = cap.eval s ∧ u (reg (b+5)) = a.eval s ∧
        Changes c (.start s.input) w v [] u

def Finishes : Prop :=
  ∀ (accept : Expr) {r b : ℕ} (e : Env b), b+11+space (flag accept) ≤ r →
    ∃ c : LBank.Script r, ∀ (s : Grid.Register.Store) (m w : ℕ) (v : File r),
      SmallAll s m → v (reg (b+5)) ≤ m → allowance (flag accept) m < 2^w →
      Fits v w → Holds e s v →
      Writes c (.start s.input) w b v (accept.test (s.push (v (reg (b+5))))).toNat

theorem preBound_poly (n pad ruler cap a : Expr) :
    HasBound (fun m _ => preBound n pad ruler cap a m) :=
  bound_add (bound_add (bound_add (bound_add (allowance_poly n) (allowance_poly pad))
    (allowance_poly (rulerWord ruler))) (allowance_poly cap)) (allowance_poly a)

end Grid.LPath
