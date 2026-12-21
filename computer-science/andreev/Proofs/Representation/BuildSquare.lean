import SquareField
import EmbedField

namespace Andreev.Bit

open DG285.Membership.FieldInput

attribute [local instance] BuildInput.squareFin BuildInput.squareIrred BuildInput.squareChar

/-- Nothing beyond the original description is required to tabulate the arithmetic
and the inclusion into the field of square order. -/
theorem BuildInput.squareExtension :
    FieldTime BuildInput.word BuildInput.squareNumber ∧
    ∃ ι : ∀ i : BuildInput, AdjoinRoot i.f →+* AdjoinRoot i.squareF,
      MapTime BuildInput.word BuildInput.number BuildInput.squareNumber (fun i a => ι i a) := by
  have input := (WordTime.self BuildInput.word).right.right
  have poly := PolyCost.ofMonic (p := BuildInput.p) (f := BuildInput.f) BuildInput.monic
    input.left.left input.left.right.left input.left.right.right
  exact ⟨squareTime, squareTime.embedSquare BuildInput.monic poly input.left.left
    input.left.right.left input.right.left BuildInput.squareOrder⟩

#print axioms BuildInput.squareExtension

end Andreev.Bit
