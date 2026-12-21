import OddRequest
import TruthTime

namespace Andreev.Bit

open DG285.Membership.FieldInput

theorem FieldRequest.tests {I : Type*} (i : I → FieldRequest) :
    WordTime (fun j => (i j).word) (fun j => [truthBit ((i j).k ≤ Q (i j).f / 3)]) ∧
    WordTime (fun j => (i j).word) (fun j => [truthBit ((i j).f.natDegree = 2 ∨ (i j).f.natDegree = 4)]) ∧
    WordTime (fun j => (i j).word) (fun j => [truthBit ((i j).f.natDegree * (i j).s ^ 2 ≤ (i j).p)]) := by
  let x := fun j => (i j).word
  have env := WordTime.self x
  have size := env.right.left
  have field := env.right.right.left
  have prime := field.left
  have degree := field.right.left
  have order := env.right.right.right.left
  have cap := env.right.right.right.right
  refine ⟨(cap.le (order.div (WordTime.fixed x (marks 3)))).ofDecide, ?_, ?_⟩
  · have two := (degree.equal (WordTime.fixed x (marks 2))).ofDecide
    have four := (degree.equal (WordTime.fixed x (marks 4))).ofDecide
    exact (two.truthNot.truthAnd four.truthNot).truthNot.congr (fun _ => rfl)
      (fun _ => by
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [truthBit_iff]
        tauto)
  · simpa only [pow_two] using (((degree.mul (size.mul size)).le prime).ofDecide)

#print axioms Andreev.Bit.FieldRequest.tests

end Andreev.Bit
