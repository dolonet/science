import BuildMatrix
import WidePull
import SingleWord

namespace Andreev.Bit

open Andreev.Projection DG285.Membership.FieldInput

def WideInput.atOrder (i : WideInput) (u : FieldScope) (k : ℕ → ℕ) : Prop :=
  i.cap = k (Q i.a.f) ∧ (match u with
    | .all => True
    | .primes => i.a.f.natDegree = 1
    | .powers p => i.a.p = p)

theorem WideInput.binary_time {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    (f : I → WideInput) (M : ∀ j, (f j).a.Cells)
    (env : WordTime x (fun j => (f j).raw)) (cells : WordTime x (fun j => List.ofFn (M j))) :
    WordTime x (fun j => (f j).a.binary (M j)) := by
  have head := env.right.right.left
  exact MatrixCost.serialize (r := fun j => ((f j).a.data (M j)).raw)
    ⟨head.left,head.right.left,head.right.right,cells⟩

noncomputable def WideInput.toWitness {u : FieldScope} {k : ℕ → ℕ} {nz : Bool}
    (i : WideInput) (M : i.a.Cells) (hi : i.atOrder u k)
    (hz : nz = true → ∀ j, M (finProdFinEquiv (j,(index i.a.f i.a.monic).symm 0)) = true) :
    {g : BoundedPolynomial (AdjoinRoot i.a.f) i.cap // Eligible (index i.a.f i.a.monic) M nz g} ≃
      {w // matrixWitness u nz k (i.a.binary M) w} := by
  letI : Fact (Irreducible (i.a.data M).f) := i.a.irr
  have good : u.includes nz (i.a.data M).raw := by
    refine ⟨?_,fun h => ((i.a.data M).zeroCells_iff).mpr (hz h)⟩
    cases u <;> exact hi.2
  rw [hi.1]
  exact (i.a.data M).witnessEquiv good k

#print axioms WideInput.atOrder
#print axioms WideInput.binary_time
#print axioms WideInput.toWitness

end Andreev.Bit
