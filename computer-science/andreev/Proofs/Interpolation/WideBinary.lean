import WideWitness
import WideOffset

namespace Andreev.Bit

open DG285.Membership.FieldInput

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {f : I → WideInput} {w : ∀ i, (f i).Table} {u : FieldScope} {k : ℕ → ℕ}

theorem WideInput.Timed.plain (h : WideInput.Timed x f w)
    (env : WordTime x (fun j => (f j).raw)) (ok : ∀ j, (f j).atOrder u k) :
    ∃ out : I → List Bool, WordTime x out ∧
      ∀ j, Nonempty ({b // (f j).a.c.accepted b} ≃
        {b // matrixWitness u false k (out j) b}) := by
  let e (j : I) := index (f j).a.f (f j).a.monic
  let M (j : I) := entries (e j) (w j)
  refine ⟨_,WideInput.binary_time f M env h.cells,?_⟩
  intro j
  exact ⟨(entriesEligible (e j) (w j)).symm.trans
    ((f j).toWitness (M j) (ok j) (nz := false) (by intro ht; cases ht))⟩

theorem WideInput.Timed.nonzero (h : WideInput.Timed x f w)
    (env : WordTime x (fun j => (f j).raw)) (ok : ∀ j, (f j).atOrder u k)
    (zero : ∀ j, (f j).a.c.accepted (zeroAssignment _)) :
    ∃ out : I → List Bool, WordTime x out ∧
      ∀ j, Nonempty ({b : {b // (f j).a.c.accepted b} // b.val ≠ zeroAssignment _} ≃
        {b // matrixWitness u true k (out j) b}) := by
  let e (j : I) := index (f j).a.f (f j).a.monic
  let a (j : I) : {b // (f j).a.c.accepted b} := ⟨zeroAssignment _,zero j⟩
  let M (j : I) := offsetMatrix (e j) (entries (e j) (w j)) (forwardPoly (w j) (a j))
  refine ⟨_,WideInput.binary_time f M env (h.shifted env zero),?_⟩
  intro j
  exact ⟨(offsetEntries (e j) (w j) (a j)).symm.trans
    ((f j).toWitness (M j) (ok j) (nz := true) (fun _ =>
      offset_zero _ _ _ (forward_fits (e j) (w j) (a j))))⟩

#print axioms WideInput.Timed.plain
#print axioms WideInput.Timed.nonzero

end Andreev.Bit
