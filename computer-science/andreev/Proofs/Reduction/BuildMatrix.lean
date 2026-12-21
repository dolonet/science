import BuildInput

namespace Andreev.Bit

open Andreev.Projection DG285.Membership.FieldInput

abbrev BuildInput.Cells (i : BuildInput) := Fin (Q i.f * Q i.f) → Bool

def BuildInput.data (i : BuildInput) (M : i.Cells) : MatrixData :=
  ⟨i.p,i.f,i.monic,M⟩

def BuildInput.binary (i : BuildInput) (M : i.Cells) : List Bool :=
  (i.data M).raw.serialize

theorem BuildInput.binary_time {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    (f : I → BuildInput) (M : ∀ j, (f j).Cells)
    (env : WordTime x (fun j => (f j).word))
    (cells : WordTime x (fun j => List.ofFn (M j))) :
    WordTime x (fun j => (f j).binary (M j)) := by
  have head := env.right.right.left
  exact MatrixCost.serialize (r := fun j => ((f j).data (M j)).raw)
    ⟨head.left,head.right.left,head.right.right,cells⟩

variable {u : FieldScope} {k : ℕ → ℕ} {nz : Bool}

theorem BuildInput.includes (i : BuildInput) (M : i.Cells) (hi : i.atOrder u k)
    (hz : nz = true → ∀ j, M (finProdFinEquiv (j,(index i.f i.monic).symm 0)) = true) :
    u.includes nz (i.data M).raw := by
  refine ⟨?_,fun h => ((i.data M).zeroCells_iff).mpr (hz h)⟩
  cases u <;> exact hi.2

noncomputable def BuildInput.toWitness (i : BuildInput) (M : i.Cells) (hi : i.atOrder u k)
    (hz : nz = true → ∀ j, M (finProdFinEquiv (j,(index i.f i.monic).symm 0)) = true) :
    {g : BoundedPolynomial (AdjoinRoot i.f) i.k // Eligible (index i.f i.monic) M nz g} ≃
      {w // matrixWitness u nz k (i.binary M) w} := by
  letI : Fact (Irreducible (i.data M).f) := i.irr
  have e := (i.data M).witnessEquiv (i.includes M hi hz) k
  rw [hi.1]
  exact e

#print axioms BuildInput.binary_time
#print axioms BuildInput.includes
#print axioms BuildInput.toWitness

end Andreev.Bit
