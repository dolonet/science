import UniversalCircuit
import SwitchOrder

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Membership.FieldInput Polynomial

/-- Only the size, field and cap are supplied. -/
structure UniversalInput (A : ℕ) where
  size : CircuitSize
  p : ℕ
  [hp : Fact p.Prime]
  f : Polynomial (ZMod p)
  monic : f.Monic
  [irr : Fact (Irreducible f)]
  k : ℕ
  room : (A : ℝ) * (size.val : ℝ) * Real.logb 2 size.val * Real.logb 2 (Q f) ≤
    min (k : ℝ) (Real.sqrt (Q f))
  upper : k ≤ Q f / 3

attribute [instance] UniversalInput.hp UniversalInput.irr

def UniversalFamily.constant (u : UniversalFamily) := 97008000000 * u.factor

variable {A : ℕ}

noncomputable def UniversalInput.word (i : UniversalInput A) :=
  wordPair (sizeWord i.size)
    (wordPair (wordPair (marks i.p) (wordPair (marks i.f.natDegree) (numericTable (lowerArray i.f))))
      (wordPair (marks (Q i.f)) (marks i.k)))

theorem UniversalInput.order (i : UniversalInput A) : 2 ≤ Q i.f :=
  i.hp.out.two_le.trans (Nat.le_self_pow i.irr.out.natDegree_pos.ne' _)

#print axioms UniversalInput
#print axioms UniversalInput.word
#print axioms UniversalInput.order

end Andreev.Bit
