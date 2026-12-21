import DigitProducts
import CubicFactors

open Polynomial
open scoped BigOperators

namespace Andreev.Digits

variable {E : Type*} [Field E]

/-- A pair of factors with its order fixed by the anchor. The last condition
is used only when the base-field Frobenius swaps the two roots. -/
@[ext] structure OrderedProducts (W : E[X]) (x : E) (g : Eˣ) (σ : E →+* E)
    (nonsplit : Prop) where
  p : E[X]
  m : E[X]
  product : p * m = W ^ 2
  first : p.eval x = (g : E)
  second : m.eval x = ↑(g⁻¹ : Eˣ)
  swap : nonsplit → p.map σ = m

/-- The measured label on one row, expressed without choosing inverses
for polynomial values away from that row. -/
def Reads (χ : Eˣ →* Multiplicative (ZMod 3)) (P W : E[X]) (x : E) (b : ZMod 3) : Prop :=
  ∃ w : Eˣ, (w : E) = P.eval x / W.eval x ∧ Multiplicative.toAdd (χ w) = b

theorem Reads.unique {χ : Eˣ →* Multiplicative (ZMod 3)} {P W : E[X]}
    {x : E} {a b : ZMod 3} (ha : Reads χ P W x a) (hb : Reads χ P W x b) : a = b := by
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨v, hv, rfl⟩ := hb
  rw [show u = v from Units.ext (hu.trans hv.symm)]

#print axioms Reads.unique

end Andreev.Digits
