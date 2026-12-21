import SplitBlock

namespace Andreev.Trace.Sharp

open Polynomial

private theorem div_pow_of_add {K : Type} [Field K] {x : K} (hx : x ≠ 0)
    (a : K) {i j k : ℕ} (h : i + j = k) :
    a * x ^ i / x ^ k = a / x ^ j := by
  rw [← h, pow_add, ← div_div]
  congr 1
  exact mul_div_cancel_right₀ a (pow_ne_zero i hx)

/-- The numerator used in the sharpness example passes the trace test. -/
theorem passes {K : Type} [Field K] [Fintype K] {p h P B t n m c : ℕ}
    [Fact p.Prime] [CharP K p] (hq : Fintype.card K = p ^ h) (hp : P = p ^ t)
    (hb : B * P = p ^ h) (hn : n + (P + 1) = p * c) (hm : m + (B + 1) = p * c)
    (a : K) : Pass p h (X ^ c) (Polynomial.C (a ^ P) * X ^ n - Polynomial.C a * X ^ m) := by
  intro x hx
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hx ⊢
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hn
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (zero_pow hc)
  let y := a / x ^ (B + 1)
  have hy : y ^ P = a ^ P / x ^ (P + 1) := by
    dsimp [y]
    rw [div_pow, ← pow_mul, Nat.add_mul, one_mul, hb, ← hq, pow_add,
      FiniteField.pow_card, ← pow_succ']
  have trace_step (z : K) : tr p h (z ^ p) = tr p h z := by
    have hz := tr_pow_sub hq z
    rw [tr_sub] at hz
    exact sub_eq_zero.mp hz
  have trace_iter (s : ℕ) : tr p h (y ^ (p ^ s)) = tr p h y := by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, pow_mul, trace_step, ih]
  rw [← pow_mul, Nat.mul_comm c p, sub_div, div_pow_of_add hx0 _ hn,
    div_pow_of_add hx0 _ hm, ← hy]
  change tr p h (y ^ P - y) = 0
  rw [hp, tr_sub, trace_iter, sub_self]

end Andreev.Trace.Sharp

#print axioms Andreev.Trace.Sharp.passes
