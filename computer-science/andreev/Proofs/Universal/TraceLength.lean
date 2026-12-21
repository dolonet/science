import OrderTime
import FieldTime

namespace Andreev.Bit

/-- Recover the base-field exponent from the order of its quadratic extension. -/
theorem SizeTime.squareExponent {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {k : ∀ i, Numbering (K i)} {m : I → ℕ} (ks : SizeTime x k)
    (hk : ∀ i, Fintype.card (K i) = 2 ^ (2 * m i)) :
    WordTime x (fun i => marks (m i)) := by
  have cardSize (i : I) : (k i).size = Fintype.card (K i) := by
    simpa using Fintype.card_congr (k i).elem
  have size : WordTime x (fun i => marks ((k i).size)) := ks
  have sizeGe (i : I) : 2 ≤ (k i).size := by
    rw [cardSize i]
    exact Fintype.one_lt_card
  have half := (size.logTwo sizeGe).div (WordTime.fixed x (marks 2))
  refine half.congr (fun _ => rfl) ?_
  intro i
  rw [cardSize i, hk i, Nat.log_pow (by decide : 1 < 2),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem square_power_card {m q : ℕ} (h : q = 4 ^ m) : q = 2 ^ (2 * m) := by
  rw [h, pow_mul]
  rfl

end Andreev.Bit

#print axioms Andreev.Bit.SizeTime.squareExponent
#print axioms Andreev.Bit.square_power_card
