import DigitProjection
import Mathlib.Data.Nat.Log

namespace Andreev.Signs

theorem prefix_radix {p h M : ℕ} (hp : 2 ≤ p) (hm : 0 < M) (hq : M < p ^ h) :
    ∃ j n : ℕ, j < h ∧ (2 * n + 1) * p ^ j < 3 * M ∧
      ∀ a : ℕ, a < M → a / p ^ j ≤ n ∧ a < p ^ (j + 1) := by
  let j := Nat.log p M
  let n := (M - 1) / p ^ j
  have hp' : 1 < p := hp
  have hj : j < h := (Nat.lt_pow_iff_log_lt hp' hm.ne').mp hq
  have hpow : p ^ j ≤ M := Nat.pow_log_le_self p hm.ne'
  have hnext : M < p ^ (j + 1) := Nat.lt_pow_succ_log_self hp' M
  have hmul : n * p ^ j ≤ M - 1 := Nat.div_mul_le_self (M - 1) (p ^ j)
  refine ⟨j, n, hj, ?_, ?_⟩
  · rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    omega
  · intro a ha
    exact ⟨Nat.div_le_div_right (by omega), ha.trans hnext⟩

end Andreev.Signs

#print axioms Andreev.Signs.prefix_radix
