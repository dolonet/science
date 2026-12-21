import DifferenceTime
import CeilTime
import SignRows

namespace Andreev.Bit

open Andreev.Signs

/-- Only the field and the degree are needed to select the rows. -/
theorem FieldTime.signRowsTime {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {K : I → Type} [∀ i, Field (K i)] {z : ∀ i, Numbering (K i)} {d : I → ℕ}
    (field : FieldTime x z) (size : WordTime x (fun i => marks (d i)))
    (pos : ∀ i, 0 < d i)
    (small : ∀ i, 100 * ((2*d i : ℕ) : ℝ) ≤ Real.sqrt (z i).size) :
    TestTime x z (fun i a => a ∈ signRows (z i) (d i)) := by
  have two (i : I) : 2 ≤ (z i).size := by
    letI : Fintype (K i) := Fintype.ofEquiv _ (z i).elem
    have eq := Fintype.card_congr (z i).elem
    rw [Fintype.card_fin] at eq
    exact eq.symm ▸ (show 2 ≤ Fintype.card (K i) from Fintype.one_lt_card)
  exact field.differences (sign_size_time size field.size
    (fun i => (sign_size (two i) (pos i) (small i)).2.1))

#print axioms FieldTime.signRowsTime

end Andreev.Bit
