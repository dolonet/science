import PowerSpecialization

/-! Degree and zero count for the auxiliary polynomial in the power test. -/

open Polynomial
open scoped BigOperators

namespace Andreev.PowerTest

variable {K : Type*} [Field K]

/-- Every surviving exponent has remainder an X-exponent of P, and quotient
a T-exponent of that coefficient. This also covers cancellation at the top. -/
theorem substPower_degree {Q w : ℕ} (hQ : 0 < Q) (hw : 0 < w)
    {P : K[X][X]} (hx : P.natDegree < Q) (ht : ∀ i, (P.coeff i).natDegree < w) :
    (substPower Q P).natDegree < w * Q := by
  by_cases hp : substPower Q P = 0
  · rw [hp, natDegree_zero]
    exact Nat.mul_pos hw hQ
  let N := (substPower Q P).natDegree
  by_contra! h
  have hwN : w ≤ N / Q := (Nat.le_div_iff_mul_le hQ).mpr h
  have hi := Nat.mod_lt N hQ
  have he := coeff_substPower (N / Q) hx hi
  rw [coeff_eq_zero_of_natDegree_lt ((ht _).trans_le hwN),
      mul_comm, Nat.div_add_mod] at he
  exact leadingCoeff_ne_zero.mpr hp he

/-- The factor on the B-side costs at most c(Q-1) in degree. -/
theorem auxiliary_degree {Q m c d n r : ℕ}
    (hexp : r * n + 1 = Q) (hd : d = r * c) (hm : 2 ≤ m)
    {A B : K[X][X]} {H : K[X]} (hH : H.natDegree ≤ d)
    (hAx : A.natDegree < Q) (hBx : B.natDegree < Q)
    (hAt : ∀ j, (A.coeff j).natDegree < m / 2 + c)
    (hBt : ∀ j, (B.coeff j).natDegree < m / 2) :
    (substPower Q A + substPower Q B * H ^ n).natDegree < (m / 2 + c) * Q := by
  have hQ : 0 < Q := by omega
  have h₁ := substPower_degree hQ (by omega : 0 < m / 2 + c) hAx hAt
  have h₂ := substPower_degree hQ (by omega : 0 < m / 2) hBx hBt
  refine (natDegree_add_le _ _).trans_lt (max_lt h₁ (natDegree_mul_le.trans_lt ?_))
  rw [natDegree_pow, add_mul]
  refine Nat.add_lt_add_of_lt_of_le h₂ ((Nat.mul_le_mul_left n hH).trans ?_)
  rw [hd, ← mul_assoc, mul_comm n, mul_comm c]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Sum multiplicities over the selected rows, each counted once. -/
theorem zero_of_many_orders [Fintype K] {P : K[X]} {m : ℕ} {S : Finset K}
    (hdeg : P.natDegree < m * S.card)
    (hord : ∀ x ∈ S, (X - C x) ^ m ∣ P) : P = 0 := by
  classical
  by_contra hp
  apply Nat.not_le_of_lt hdeg
  calc
    m * S.card = ∑ _x ∈ S, m := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ S, P.roots.count x := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [count_roots]
      exact (le_rootMultiplicity_iff hp).mpr (hord x hx)
    _ ≤ ∑ x, P.roots.count x := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = Multiset.card P.roots := Multiset.sum_count_eq _
    _ ≤ P.natDegree := card_roots' _

/-- Equality in the degree count does not force vanishing. -/
theorem order_count_boundary (K : Type*) [Field K] :
    ∃ (P : K[X]) (S : Finset K), P ≠ 0 ∧ P.natDegree = 1 * S.card ∧
      ∀ x ∈ S, (X - C x) ^ 1 ∣ P := by
  refine ⟨X, {0}, X_ne_zero, by simp, ?_⟩
  intro x hx
  simp [Finset.mem_singleton.mp hx]

#print axioms order_count_boundary
#print axioms substPower_degree
#print axioms auxiliary_degree
#print axioms zero_of_many_orders

end Andreev.PowerTest
