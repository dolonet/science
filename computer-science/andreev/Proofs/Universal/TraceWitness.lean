import FreshOrbit

namespace Andreev.Subfield

open Function Finset Polynomial
open scoped BigOperators

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  {r : ℕ} (q : Extension F K r)

/-- The sum of the Frobenius iterates is nonzero at some element. -/
theorem Extension.trace_witness :
    ∃ z : K, (∑ i : Fin r, q.σ^[i.val] z) ≠ 0 := by
  let P := Fintype.card F
  have hP : 1 < P := Fintype.one_lt_card
  have hr := q.length
  let p : K[X] := ∑ i : Fin r, X ^ (P ^ i.val)
  let zeroIndex : Fin r := ⟨0, by omega⟩
  have coeff_one : p.coeff 1 = 1 := by
    dsimp only [p]
    rw [finset_sum_coeff, sum_eq_single zeroIndex]
    · simp [zeroIndex]
    · intro i _ hi
      have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      have hpow : 1 < P ^ i.val := Nat.one_lt_pow hi0 hP
      simp [coeff_X_pow, hpow.ne]
    · simp
  have hp : p ≠ 0 := by
    intro h
    rw [h, coeff_zero] at coeff_one
    exact zero_ne_one coeff_one
  have deg : p.natDegree ≤ P ^ (r - 1) := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    rw [natDegree_X_pow]
    exact pow_le_pow_right (by omega) (by have := i.isLt; omega)
  have bound : p.natDegree < Fintype.card K := by
    rw [q.card]
    exact deg.trans_lt (pow_lt_pow_right hP (by omega))
  obtain ⟨z, hz⟩ := p.exists_eval_ne_zero_of_natDegree_lt_card hp
    (by simpa only [Cardinal.mk_fintype, Nat.cast_lt] using bound)
  exact ⟨z, by simpa only [p, eval_finset_sum, eval_pow, eval_X, q.iter] using hz⟩

#print axioms Andreev.Subfield.Extension.trace_witness

end Andreev.Subfield
