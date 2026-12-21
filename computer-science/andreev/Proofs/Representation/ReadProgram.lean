import Mathlib.Computability.TMComputable

namespace Andreev.Bit

inductive Op
  | add (b : Bool)
  | table (xs : List ℕ)
  | emit

inductive Token
  | inc | nop | start | tick | sep | stop | emit
  deriving DecidableEq

instance : Fintype Token :=
  Fintype.ofList [.inc,.nop,.start,.tick,.sep,.stop,.emit] (by intro t; cases t <;> simp)

def entry (a : ℕ) : List Token := List.replicate a .tick ++ [.sep]

def encodeOp : Op → List Token
  | .add b => [if b then .inc else .nop]
  | .table xs => .start :: xs.bind entry ++ [.stop]
  | .emit => [.emit]

def code (ops : List Op) : List Token := ops.bind encodeOp

/-- The output is listed in chronological order. Pushing onto an output
stack reverses this order. A successful program leaves its counter empty. -/
inductive Runs : List Op → ℕ → List Bool → Prop
  | nil : Runs [] 0 []
  | add {b : Bool} {ops : List Op} {s : ℕ} {bs : List Bool} :
      Runs ops (s + b.toNat) bs → Runs (.add b :: ops) s bs
  | table {xs : List ℕ} {ops : List Op} {s a : ℕ} {bs : List Bool} :
      xs.get? s = some a → Runs ops a bs → Runs (.table xs :: ops) s bs
  | emit {b : Bool} {ops : List Op} {bs : List Bool} :
      Runs ops 0 bs → Runs (.emit :: ops) b.toNat (b :: bs)

end Andreev.Bit
