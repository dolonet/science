import CompleteDefs

namespace Andreev.Trace

open Polynomial Finset
open scoped BigOperators

variable {K : Type} [Field K]
variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The trace preserves subtraction. -/
theorem tr_sub (h : ℕ) (x y : K) :
    tr p h (x - y) = tr p h x - tr p h y := by
  simp only [tr, sub_pow_char_pow, Finset.sum_sub_distrib]

/-- The trace of an Artin–Schreier difference vanishes. -/
theorem tr_pow_sub [Fintype K] {h : ℕ} (hq : Fintype.card K = p ^ h) (x : K) :
    tr p h (x ^ p - x) = 0 := by
  have telescopes (n : ℕ) : tr p n (x ^ p - x) = x ^ (p ^ n) - x := by
    induction n with
    | zero => simp [tr]
    | succ n ih =>
      unfold tr at *
      rw [Finset.sum_range_succ, ih, sub_pow_char_pow, ← pow_mul, ← pow_succ']
      ring
  rw [telescopes, ← hq, FiniteField.pow_card, sub_self]

private theorem tr_split (t u : ℕ) (x : K) :
    tr p (t + u) x = tr p t x + (tr p u x) ^ (p ^ t) := by
  unfold tr
  rw [Finset.sum_range_add, sum_pow_char_pow p t]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← pow_mul, pow_add, Nat.mul_comm]

private theorem denominator_le {p t j : ℕ} (hp : 1 ≤ p) (hj : j ∈ range t) :
    p * p ^ j ≤ p ^ t := by
  rw [← pow_succ']
  exact pow_le_pow_right hp (mem_range.mp hj)

private theorem block_eval_zero {t : ℕ} {C R : K[X]} {x : K} (hx : C.eval x = 0) :
    (block p t C R).eval x = 0 := by
  simp only [block, eval_finset_sum, eval_mul, eval_pow]
  apply Finset.sum_eq_zero
  intro j hj
  have hle := denominator_le (Fact.out : p.Prime).one_le hj
  have hne : p ^ t + 1 - p * p ^ j ≠ 0 := by omega
  rw [hx, zero_pow hne, zero_mul]

private theorem block_eval_of_ne_zero {t : ℕ} {C R : K[X]} {x : K} (hx : C.eval x ≠ 0) :
    (block p t C R).eval x = C.eval x ^ (p ^ t + 1) * tr p t (R.eval x / C.eval x ^ p) := by
  simp only [block, tr, eval_finset_sum, eval_mul, eval_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hle := denominator_le (Fact.out : p.Prime).one_le hj
  rw [div_pow, ← pow_mul, ← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero _ hx)).2
  calc
    _ = (C.eval x ^ (p ^ t + 1 - p * p ^ j) * C.eval x ^ (p * p ^ j)) *
        R.eval x ^ (p ^ j) := by ac_rfl
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (hle.trans (Nat.le_succ _))]

/-- Clearing denominators in the two parts of a passing trace gives a vanishing sum. -/
theorem split_block [Fintype K] {t u : ℕ} {C R : K[X]}
    (hq : Fintype.card K = p ^ (t + u)) (h : Pass p (t + u) C R) :
    ∀ x : K, (block p t C R).eval x + ((block p u C R).eval x) ^ (p ^ t) = 0 := by
  intro x
  by_cases hx : C.eval x = 0
  · rw [block_eval_zero hx, block_eval_zero hx, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
      add_zero]
  · have hcard : p ^ u * p ^ t = Fintype.card K := by
      rw [← pow_add, Nat.add_comm u t, ← hq]
    have hfactor :
        (C.eval x ^ (p ^ u + 1)) ^ (p ^ t) = C.eval x ^ (p ^ t + 1) := by
      rw [← pow_mul, Nat.add_mul, one_mul, hcard, pow_add, FiniteField.pow_card, ← pow_succ']
    rw [block_eval_of_ne_zero hx, block_eval_of_ne_zero hx, mul_pow, hfactor, ← mul_add,
      ← tr_split, h x hx, mul_zero]

#print axioms tr_sub
#print axioms tr_pow_sub
#print axioms split_block

end Andreev.Trace
