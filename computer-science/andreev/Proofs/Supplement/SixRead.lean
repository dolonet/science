import SixMatrix
import Mathlib.Data.Fintype.Pi

namespace Andreev.Six

abbrev Gate := Bool → Bool → Bool

def table (w : Fin 64) (r s : Bool) : Bool :=
  w.val.testBit (2 + r.toNat + 2*s.toNat)

def shift (w : Fin 64) : Bool × Bool := (w.val.testBit 0, w.val.testBit 1)

def run (w : Fin 64) : Gate := fun x y =>
  table w (xor x (shift w).1) (xor y (shift w).2)

def gate (u : Fin 64) : Gate := run (phi u)

def decode (u : Fin 64) : (Bool × Bool) × Gate := (shift (phi u), gate u)

theorem table_entry (w : Fin 64) (r s : Bool) :
    table w r s = run w (xor r (shift w).1) (xor s (shift w).2) := by
  unfold run
  cases h : shift w with
  | mk i j => cases i <;> cases j <;> cases s <;> cases r <;> rfl

#print axioms Andreev.Six.table_entry

end Andreev.Six
