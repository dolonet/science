import CompleteDefs

namespace Andreev.Trace

open Polynomial Finset
open scoped BigOperators

/-- The first summand determines the degree of a nonzero trace block. -/
theorem block_degree {K : Type} [Field K] {p t d : ℕ} [Fact p.Prime]
    {C R : K[X]} (ht : 0 < t) (hc : 0 < C.natDegree) (hr : R ≠ 0) (hd : 0 < d)
    (he : R.natDegree + d = (p - 1) * C.natDegree) :
    block p t C R ≠ 0 ∧ (block p t C R).natDegree + d = p ^ t * C.natDegree := by
  let term (j : ℕ) := C ^ (p ^ t + 1 - p * p ^ j) * R ^ (p ^ j)
  have hp : p.Prime := Fact.out
  have hC : C ≠ 0 := by
    rintro rfl
    simp at hc
  have term_ne (j : ℕ) : term j ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hC) (pow_ne_zero _ hr)
  have degree_balance : R.natDegree + (C.natDegree + d) = p * C.natDegree := calc
    R.natDegree + (C.natDegree + d) = (R.natDegree + d) + C.natDegree := by ac_rfl
    _ = (p - 1 + 1) * C.natDegree := by rw [he, add_mul, one_mul]
    _ = _ := by rw [Nat.sub_add_cancel hp.one_lt.le]
  have term_degree {j : ℕ} (hj : j ∈ range t) :
      (term j).natDegree + (C.natDegree + d) * p ^ j = (p ^ t + 1) * C.natDegree := by
    have term_power_le : p * p ^ j ≤ p ^ t + 1 := by
      rw [← pow_succ']
      exact (Nat.pow_le_pow_right hp.pos (mem_range.mp hj)).trans (Nat.le_succ _)
    change (C ^ (p ^ t + 1 - p * p ^ j) * R ^ (p ^ j)).natDegree + _ = _
    rw [natDegree_mul (pow_ne_zero _ hC) (pow_ne_zero _ hr), natDegree_pow, natDegree_pow]
    calc
      _ = (p ^ t + 1 - p * p ^ j) * C.natDegree +
          (R.natDegree + (C.natDegree + d)) * p ^ j := by ring
      _ = ((p ^ t + 1 - p * p ^ j) + p * p ^ j) * C.natDegree := by
        rw [degree_balance]
        ring
      _ = _ := by rw [Nat.sub_add_cancel term_power_le]
  have zero_mem : 0 ∈ range t := mem_range.mpr ht
  have first_degree := term_degree zero_mem
  simp only [pow_zero, mul_one] at first_degree
  have other_degree_lt {j : ℕ} (hj : j ∈ range t) (hne : j ≠ 0) :
      (term j).natDegree < (term 0).natDegree := by
    have power_gt : 1 < p ^ j := Nat.one_lt_pow hne hp.one_lt
    have difference_gt : C.natDegree + d < (C.natDegree + d) * p ^ j := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left power_gt (by omega : 0 < C.natDegree + d)
    have hjDegree := term_degree hj
    omega
  change (∑ j in range t, term j) ≠ 0 ∧ (∑ j in range t, term j).natDegree + d = _
  have top_coeff_ne : (∑ j in range t, term j).coeff (term 0).natDegree ≠ 0 := by
    rw [finset_sum_coeff, Finset.sum_eq_single 0]
    · rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (term_ne 0)
    · intro j hj hne
      exact coeff_eq_zero_of_natDegree_lt (other_degree_lt hj hne)
    · exact fun hz => (hz zero_mem).elim
  have degree_le : (∑ j in range t, term j).natDegree ≤ (term 0).natDegree := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    by_cases h : j = 0
    · simp [h]
    · exact (other_degree_lt hj h).le
  refine ⟨?_, ?_⟩
  · intro h
    exact top_coeff_ne (by simp [h])
  · rw [le_antisymm degree_le (le_natDegree_of_ne_zero top_coeff_ne)]
    rw [add_mul, one_mul] at first_degree
    omega

#print axioms block_degree

end Andreev.Trace
