import PortUses

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll

def GateLeft : GateTag → Bool
  | .inr (.inr _) => true
  | _ => false

def GateRight : GateTag → Bool
  | .inr (.inr (.inr _)) => true
  | _ => false

def gateOp : GateTag → Bool → Bool → Bool
  | .inl _, x, _ => x
  | .inr (.inl b), _, _ => b
  | .inr (.inr (.inl (a,b))), x, _ => if x then b else a
  | .inr (.inr (.inr (a,b,c,d))), x, y =>
    if x then (if y then d else c) else (if y then b else a)

variable {n m : ℕ}

/-- The s data blocks precede s node blocks and a copy of the output.
Position 2 in a node block is its output, 0 and 1 are its two arguments. -/
def gateNeed (s : ℕ) (C : RawCircuit n m) (i j : ℕ) : Prop :=
  (∃ a : Fin n, i = 4*a.val ∧ j = 4*(s + (C.input a).val)) ∨
  (∃ u, GateLeft (gateTag (C.node u)) = true ∧
    i = 4*(s + (leftAddress C u).val) + 2 ∧ j = 4*(s + u.val)) ∨
  (∃ u, GateRight (gateTag (C.node u)) = true ∧
    i = 4*(s + (rightAddress C u).val) + 2 ∧ j = 4*(s + u.val) + 1) ∨
  (i = 4*(s + C.output.val) + 2 ∧ j = 4*(2*s))

def topOp (s : ℕ) (C : RawCircuit n m) (r : ℕ) : Bool → Bool → Bool :=
  if h : s ≤ r ∧ r-s < m then gateOp (gateTag (C.node ⟨r-s,h.2⟩))
  else if r = 2*s then fun a _ => a else fun _ _ => false

#print axioms gateNeed
#print axioms topOp

end Andreev.Bit
