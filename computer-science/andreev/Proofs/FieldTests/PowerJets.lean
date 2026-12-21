import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval
import Mathlib.Tactic.Ring

open scoped BigOperators
open Polynomial

namespace Andreev.PowerJets

variable {K L : Type*} [CommSemiring K] [CommSemiring L]

/-- At each order, multiplication by the corresponding power of the
denominator gives the image of a polynomial with the stated degree bound. -/
def ClearsWithDegree (embed : Polynomial K →+* L) (H : Polynomial K)
    (base slope : ℕ) (P : Polynomial L) : Prop :=
  ∀ i : ℕ, ∃ U : Polynomial K,
    embed H ^ i * P.coeff i = embed U ∧ U.natDegree ≤ base + i * slope

namespace ClearsWithDegree

variable {embed : Polynomial K →+* L} {H : Polynomial K}
variable {a b d : ℕ} {P Q : Polynomial L}

theorem one : ClearsWithDegree embed H 0 d 1 := by
  intro i
  cases i with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ i => exact ⟨0, by simp [coeff_one], by simp⟩

theorem add (hP : ClearsWithDegree embed H a d P)
    (hQ : ClearsWithDegree embed H a d Q) : ClearsWithDegree embed H a d (P + Q) := by
  intro i
  obtain ⟨U, hU, dU⟩ := hP i
  obtain ⟨V, hV, dV⟩ := hQ i
  exact ⟨U + V, by rw [coeff_add, mul_add, hU, hV, map_add],
    by simpa only [max_self] using natDegree_add_le_of_le dU dV⟩

theorem mul (hP : ClearsWithDegree embed H a d P)
    (hQ : ClearsWithDegree embed H b d Q) :
    ClearsWithDegree embed H (a + b) d (P * Q) := by
  classical
  choose U hU dU using hP
  choose V hV dV using hQ
  intro i
  refine ⟨∑ jk ∈ Finset.antidiagonal i, U jk.1 * V jk.2, ?_, ?_⟩
  · rw [coeff_mul, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro jk hjk
    have hij := Finset.mem_antidiagonal.mp hjk
    rw [← hij, pow_add, map_mul, ← hU, ← hV]
    ring
  · apply natDegree_sum_le_of_forall_le
    intro jk hjk
    have hij := Finset.mem_antidiagonal.mp hjk
    calc
      (U jk.1 * V jk.2).natDegree ≤ (a + jk.1 * d) + (b + jk.2 * d) :=
        natDegree_mul_le_of_le (dU jk.1) (dV jk.2)
      _ = a + b + i * d := by rw [← hij, Nat.add_mul]; ac_rfl

theorem pow (hP : ClearsWithDegree embed H 0 d P) (n : ℕ) :
    ClearsWithDegree embed H 0 d (P ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using one (embed := embed) (H := H) (d := d)
  | succ n ih => simpa only [pow_succ, Nat.zero_add] using ih.mul hP

theorem of_polynomial {S : Polynomial (Polynomial K)}
    (hH : H.natDegree ≤ d) (hS : ∀ i, (S.coeff i).natDegree ≤ a) :
    ClearsWithDegree embed H a d (S.map embed) := by
  intro i
  refine ⟨H ^ i * S.coeff i, by rw [coeff_map, map_mul, map_pow], ?_⟩
  exact (natDegree_mul_le_of_le (natDegree_pow_le_of_le i hH) (hS i)).trans
    (by rw [Nat.add_comm])

end ClearsWithDegree

section Field

variable {F : Type*} [Field F]

/-- Normalize a polynomial in the shift variable by dividing by its constant
coefficient. Each positive-order coefficient requires one factor of the
denominator to clear. -/
theorem normalized_clearsWithDegree
    (embed : Polynomial K →+* F) (H : Polynomial K)
    (Q : Polynomial (Polynomial K)) {d : ℕ}
    (hne : embed H ≠ 0) (hQ0 : Q.coeff 0 = H)
    (hH : H.natDegree ≤ d) (hQ : ∀ i, (Q.coeff i).natDegree ≤ d) :
    ClearsWithDegree embed H 0 d ((Q.map embed) * C ((embed H)⁻¹)) := by
  intro i
  cases i with
  | zero => exact ⟨1, by simp [coeff_map, hQ0, hne], by simp⟩
  | succ i =>
    refine ⟨H ^ i * Q.coeff (i + 1), ?_, ?_⟩
    · simp only [coeff_mul_C, coeff_map, map_mul, map_pow]
      calc
        embed H ^ (i + 1) * (embed (Q.coeff (i + 1)) * (embed H)⁻¹) =
            (embed H ^ i * embed (Q.coeff (i + 1))) * (embed H * (embed H)⁻¹) := by
          rw [pow_succ]
          ring
        _ = _ := by simp [hne]
    · apply (natDegree_mul_le_of_le (natDegree_pow_le_of_le i hH) (hQ (i + 1))).trans
      rw [Nat.succ_mul, Nat.zero_add]

#print axioms ClearsWithDegree.mul
#print axioms ClearsWithDegree.pow
#print axioms normalized_clearsWithDegree

end Field

end Andreev.PowerJets
