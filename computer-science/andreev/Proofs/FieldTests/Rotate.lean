import CompleteDefs

namespace Andreev.Trace

open Polynomial Finset
open scoped BigOperators

/-- Raising the values of a polynomial to a Frobenius power rotates its exponents. -/
theorem rotate {K : Type} [Field K] [Fintype K] {p t B c : ℕ} [Fact p.Prime] [CharP K p]
    (V : K[X]) (hB : 0 < B) (hq : Fintype.card K = p^t * B)
    (hc : 0 < c) (hle : c ≤ p^t) (hv : V.natDegree < c*B) :
    ∃ W : K[X], W.natDegree < Fintype.card K ∧
      (∀ x : K, W.eval x = (V.eval x)^(p^t)) ∧
      ∀ i : ℕ, c ≤ i % (p^t) → W.coeff i = 0 := by
  let P := p ^ t
  let exponent (j : ℕ) := (j % B) * P + j / B
  let term (j : ℕ) := monomial (exponent j) (V.coeff j ^ P)
  have quotient_lt {j : ℕ} (hj : j ∈ range (c * B)) : j / B < c :=
    (Nat.div_lt_iff_lt_mul hB).2 (mem_range.mp hj)
  refine ⟨∑ j in range (c * B), term j, ?_, ?_, ?_⟩
  · have degree_le : (∑ j in range (c * B), term j).natDegree ≤ Fintype.card K - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro j hj
      have exponent_lt : exponent j < Fintype.card K := calc
        exponent j < (j % B) * P + P :=
          Nat.add_lt_add_left ((quotient_lt hj).trans_le hle) _
        _ = (j % B).succ * P := (Nat.succ_mul _ _).symm
        _ ≤ B * P := Nat.mul_le_mul_right P (Nat.mod_lt j hB)
        _ = Fintype.card K := (hq.trans (Nat.mul_comm P B)).symm
      exact (natDegree_monomial_le _).trans (by omega)
    have card_pos : 0 < Fintype.card K := by
      rw [hq]
      exact Nat.mul_pos (hc.trans_le hle) hB
    omega
  · intro x
    have eval_V : V.eval x = ∑ j in range (c * B), V.coeff j * x ^ j := by
      simpa only [eval_finset_sum, eval_monomial] using
        congrArg (fun F : K[X] => F.eval x) (V.as_sum_range' _ hv)
    rw [eval_finset_sum, eval_V, sum_pow_char_pow p t]
    apply Finset.sum_congr rfl
    intro j _
    have exponent_eq : j * P = (j % B) * P + (P * B) * (j / B) := calc
      j * P = (j % B + B * (j / B)) * P :=
        congrArg (fun n => n * P) (Nat.mod_add_div j B).symm
      _ = _ := by ring
    have pow_eq : x ^ (j * P) = x ^ exponent j := by
      rw [exponent_eq, pow_add, pow_mul x (P * B) (j / B), ← hq, FiniteField.pow_card,
        ← pow_add]
    simp only [term, eval_monomial, mul_pow, ← pow_mul, pow_eq]
  · intro i hi
    rw [finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    have remainder_eq : exponent j % P = j / B := by
      change ((j % B) * P + j / B) % P = j / B
      rw [Nat.mul_comm (j % B), Nat.mul_add_mod,
        Nat.mod_eq_of_lt ((quotient_lt hj).trans_le hle)]
    have exponent_ne : exponent j ≠ i := by
      intro heq
      rw [heq] at remainder_eq
      exact (Nat.not_le_of_lt (quotient_lt hj)) (remainder_eq ▸ hi)
    simp only [term, coeff_monomial, if_neg exponent_ne]

#print axioms rotate

end Andreev.Trace
