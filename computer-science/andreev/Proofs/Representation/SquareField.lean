import InputPlacement
import ChosenField
import ModulusTime
import WordMultiply
import Mathlib.Algebra.CharP.Algebra

namespace Andreev.Bit

open DG285.Membership.FieldInput Polynomial

noncomputable def BuildInput.squareF (i : BuildInput) :=
  DG29.Presentation.modulus i.p (i.f.natDegree * 2)

theorem BuildInput.squareMonic (i : BuildInput) : i.squareF.Monic :=
  DG29.Presentation.monic _ _

private theorem BuildInput.squareDegreeNeZero (i : BuildInput) : i.f.natDegree * 2 ≠ 0 :=
  (Nat.mul_pos i.irr.out.natDegree_pos (by decide)).ne'

theorem BuildInput.squareIrred (i : BuildInput) : Fact (Irreducible i.squareF) :=
  ⟨DG29.Presentation.irreducible _ _ i.squareDegreeNeZero⟩

noncomputable def BuildInput.squareFin (i : BuildInput) : Fintype (AdjoinRoot i.squareF) :=
  residueFintype i.squareF i.squareMonic

attribute [local instance] BuildInput.squareFin BuildInput.squareIrred

theorem BuildInput.squareChar (i : BuildInput) : CharP (AdjoinRoot i.squareF) i.p :=
  charP_of_injective_algebraMap' (ZMod i.p) (AdjoinRoot i.squareF) i.p

noncomputable def BuildInput.squareNumber (i : BuildInput) : Numbering (AdjoinRoot i.squareF) :=
  Numbering.ofEquiv (index i.squareF i.squareMonic)

theorem BuildInput.squareOrder (i : BuildInput) : Fintype.card (AdjoinRoot i.squareF) = (Q i.f)^2 := by
  rw [card_residue i.squareF i.squareMonic]
  change i.p ^ (DG29.Presentation.modulus i.p (i.f.natDegree * 2)).natDegree = (i.p ^ i.f.natDegree)^2
  rw [DG29.Presentation.degree, pow_mul]

theorem BuildInput.squareTime : FieldTime BuildInput.word BuildInput.squareNumber := by
  let d (i : BuildInput) := i.f.natDegree * 2
  have input := WordTime.self BuildInput.word
  have base := input.right.right.left.left
  have oldDegree := input.right.right.left.right.left
  have oldOrder := input.right.right.right.left
  have degree : WordTime BuildInput.word (fun i => marks (d i)) :=
    oldDegree.mul (WordTime.fixed BuildInput.word (marks 2))
  have order : WordTime BuildInput.word (fun i => marks (i.p ^ d i)) :=
    (oldOrder.mul oldOrder).congr (fun _ => rfl) (fun i => by
      change marks ((i.p ^ i.f.natDegree) * (i.p ^ i.f.natDegree)) = marks (i.p ^ d i)
      dsimp only [d]
      rw [pow_mul, pow_two])
  have lower := WordTime.modulusArray (p := BuildInput.p) (d := d) base degree order
    BuildInput.squareDegreeNeZero
  have degreeEq (i : BuildInput) : i.squareF.natDegree = d i :=
    DG29.Presentation.degree _ _
  exact extension_field_time (p := BuildInput.p) (f := BuildInput.squareF) BuildInput.squareMonic
    base (degree.congr (fun _ => rfl) (fun i => congrArg marks (degreeEq i).symm)) lower
    (order.congr (fun _ => rfl) (fun i => congrArg (fun n => marks (i.p ^ n)) (degreeEq i).symm))

#print axioms BuildInput.squareF
#print axioms BuildInput.squareMonic
#print axioms BuildInput.squareIrred
#print axioms BuildInput.squareFin
#print axioms BuildInput.squareChar
#print axioms BuildInput.squareNumber
#print axioms BuildInput.squareOrder
#print axioms BuildInput.squareTime

end Andreev.Bit
