import Mathlib.Data.Nat.Log

namespace Andreev.Bit

def rateNeed (C s q : Nat) := C*s*(Nat.log 2 q + 1)^2

def RateCheck (C s q k : Nat) : Prop :=
  2 ≤ q ∧ rateNeed C s q ≤ k ∧ k ≤ q ∧ rateNeed C s q ^ 2 * q ≤ (q-k)^2

end Andreev.Bit
