import BuildMatrix
import BuildOutput

namespace Andreev.Bit

open DG285.Membership.FieldInput

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {w : Construction} {u : FieldScope} {k : ℕ → ℕ}

theorem plain_output (h : WordTime BuildInput.word
      (fun i => List.ofFn (entries (index i.f i.monic) (w i))))
    (f : I → BuildInput) (env : WordTime x (fun j => (f j).word))
    (ok : ∀ j, (f j).atOrder u k) :
    ∃ out : I → List Bool, WordTime x out ∧
      ∀ j, Nonempty ({b // (f j).c.accepted b} ≃
        {b // matrixWitness u false k (out j) b}) := by
  let e (j : I) := index (f j).f (f j).monic
  let M (j : I) := entries (e j) (w (f j))
  refine ⟨_,BuildInput.binary_time f M env (env.trans (h.reindex f)),?_⟩
  intro j
  exact ⟨(entriesEligible (e j) (w (f j))).symm.trans
    ((f j).toWitness (M j) (ok j) (nz := false) (by intro h; cases h))⟩

theorem BuildTime.nonzero_output (h : BuildTime w) (f : I → BuildInput)
    (env : WordTime x (fun j => (f j).word)) (ok : ∀ j, (f j).atOrder u k)
    (zero : ∀ j, (f j).c.accepted (zeroAssignment _)) :
    ∃ out : I → List Bool, WordTime x out ∧
      ∀ j, Nonempty ({b : {b // (f j).c.accepted b} // b.val ≠ zeroAssignment _} ≃
        {b // matrixWitness u true k (out j) b}) := by
  let e (j : I) := index (f j).f (f j).monic
  let a (j : I) : {b // (f j).c.accepted b} := ⟨zeroAssignment _,zero j⟩
  let M (j : I) :=
    offsetMatrix (e j) (entries (e j) (w (f j))) (forwardPoly (w (f j)) (a j))
  refine ⟨_,BuildInput.binary_time f M env (h.offset f env zero),?_⟩
  intro j
  exact ⟨(offsetEntries (e j) (w (f j)) (a j)).symm.trans
    ((f j).toWitness (M j) (ok j) (nz := true) (fun _ =>
      offset_zero _ _ _ (forward_fits (e j) (w (f j)) (a j))))⟩

#print axioms plain_output
#print axioms BuildTime.nonzero_output

end Andreev.Bit
