import FactorVolume

namespace Andreev.Cuts

open Andreev.Projection

variable {V L : Type}

/-- Retain precisely the letters whose indices lie in the given part. -/
noncomputable def slice (I : Finset V) (x : V → L) : V × L →₀ ℕ :=
  ∑ i ∈ I, Finsupp.single (i,x i) 1

theorem slice_apply [DecidableEq V] [DecidableEq L] (I : Finset V)
    (x : V → L) (i : V) (a : L) :
    slice I x (i,a) = if i ∈ I ∧ x i = a then 1 else 0 := by
  by_cases h : i ∈ I
  · rw [slice, Finsupp.finset_sum_apply, Finset.sum_eq_single_of_mem i h]
    · simp [Finsupp.single_apply,h]
    · intro j _ hj
      simp [Finsupp.single_apply, hj]
  · rw [slice, Finsupp.finset_sum_apply, if_neg (by simp [h])]
    apply Finset.sum_eq_zero
    intro j hj
    have ne : j ≠ i := fun e => h (e ▸ hj)
    simp [Finsupp.single_apply, ne]

#print axioms slice_apply

end Andreev.Cuts
