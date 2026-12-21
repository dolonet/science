import Mathlib.Data.Nat.Bitwise

namespace Andreev.SixCheck

def packedLowMask (width : Nat) : Nat :=
  (1 <<< width) - 1

/-- One bit at the start of each row. The row width must be positive. -/
def packedLanes (width rows : Nat) : Nat :=
  packedLowMask (width * rows) / packedLowMask width

def packedRow (width matrix i : Nat) : Nat :=
  (matrix >>> (width * i)) &&& packedLowMask width

/-- Add pivot row j to every other row whose column j is set. -/
def packedStep (width lanes j matrix : Nat) : Nat :=
  let column := (matrix >>> j) &&& lanes
  let pivot := 1 <<< (width * j)
  let selected := column ^^^ (column &&& pivot)
  matrix ^^^ (selected * packedRow width matrix j)

def packedRun (width lanes : Nat) : Nat → Nat → Nat → Nat
  | 0, _, matrix => matrix
  | steps + 1, j, matrix =>
    packedRun width lanes steps (j + 1) (packedStep width lanes j matrix)

theorem packedRun_append (width lanes before after j matrix : Nat) :
    packedRun width lanes (before + after) j matrix =
      packedRun width lanes after (j + before) (packedRun width lanes before j matrix) := by
  induction before generalizing j matrix with
  | zero => simp [packedRun]
  | succ before ih =>
    simp only [Nat.succ_add, packedRun, ih, Nat.add_succ]

def packedIdentity (width rows : Nat) : Nat :=
  packedLanes (width + 1) rows

theorem packedRun_two : packedRun 2 (packedLanes 2 2) 2 0 7 = packedIdentity 2 2 := rfl

#print axioms Andreev.SixCheck.packedRun_append
#print axioms Andreev.SixCheck.packedRun_two

end Andreev.SixCheck
