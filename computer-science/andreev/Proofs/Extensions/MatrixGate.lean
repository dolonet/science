import GridCircuitTime
import PrivateDigit
import PacketMatrix

namespace Andreev.MatrixGate

open DG285.Grid Matrix

variable {F : Type} [Field F] {n s : ℕ}

def Good (u : F) : Prop := u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1

def pack (u : F) (l r : Bool) : F := (l.toNat : F) + u * (r.toNat : F)

def wire (u : F) (j i : Fin s) : Node n j.val → F
  | .input _ | .constant _ => 0
  | .unary l _ => if i = predecessor j l then 1 else 0
  | .binary l r _ =>
      (if i = predecessor j l then 1 else 0) + (if i = predecessor j r then u else 0)

def mat (c : Circuit n s) (u : F) : Matrix (Fin s) (Fin s) F :=
  Matrix.of fun j i => wire u j i (c.node j)

def vector (F : Type) [Field F] (v : Fin s → Bool) (j : Fin s) : F := (v j).toNat

/-- At an input which is also the output, reserve one extra allowed pair.
The second reading at every input is zero, so this pair is never realized. -/
def rule (c : Circuit n s) (u : F) (j : Fin s) (d y : F) : Prop :=
  (∃ t : Record, Legal (c.node j) t ∧ d = (t.result.toNat : F) ∧
    y = pack u t.left t.right ∧ (j = c.output → t.result = true)) ∨
  ((∃ i, j = c.input i) ∧ j = c.output ∧ d = 0 ∧ y = 1)

def mark (F : Type) [Field F] (c : Circuit n s) (i : Fin n) (b : Bool) : F × F :=
  ((b.toNat : F), if c.input i = c.output ∧ b = false then 1 else 0)

theorem input_zero (c : Circuit n s) (u : F) (d : Fin s → F) (i : Fin n) :
    (mat c u *ᵥ d) (c.input i) = 0 := by
  simp [mulVec, dotProduct, mat, c.input_node, wire]

#print axioms rule
#print axioms mat
#print axioms input_zero

end Andreev.MatrixGate
