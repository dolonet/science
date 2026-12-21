import LiftRoots
import LiftThird
import LiftFifth

namespace Andreev.Nonprime

variable {p h : ℕ}

theorem third_dimension (hp : 2 ≤ p) (hh : h = 3 ∨ 5 ≤ h) :
    root 3 (p^h) ≤ (↑(p^((h-1)/2) : ℕ) : ℝ) := by
  apply le_of_pow_le_pow_left (by decide : (3 : ℕ) ≠ 0) (by positivity)
  rw [root_pow _ (by decide)]
  exact_mod_cast third_bound hp hh

theorem fifth_prime (hp : 2 ≤ p) (hh : 5 ≤ h) : (p : ℝ) ≤ root 5 (p^h) := by
  apply le_of_pow_le_pow_left (by decide : (5 : ℕ) ≠ 0) (root_nonneg _ _)
  rw [root_pow _ (by decide)]
  exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < p) hh

theorem fifth_trace (hp : 2 ≤ p) (hh : 5 ≤ h) :
    (↑(h*p : ℕ) : ℝ) ≤ 6 * root 5 (p^h) := by
  apply le_of_pow_le_pow_left (by decide : (5 : ℕ) ≠ 0)
    (mul_nonneg (by norm_num) (root_nonneg _ _))
  rw [mul_pow,root_pow _ (by decide)]
  exact_mod_cast fifth_bound hp hh

theorem fifth_third (hp : 2 ≤ p) (h : ℕ) : root 5 (p^h) ≤ root 3 (p^h) :=
  root_le (Nat.one_le_pow _ _ (by omega)) (by decide) (by decide)

theorem sixth_fifth (hp : 2 ≤ p) (h : ℕ) : root 6 (p^h) ≤ root 5 (p^h) :=
  root_le (Nat.one_le_pow _ _ (by omega)) (by decide) (by decide)

#print axioms third_dimension
#print axioms fifth_prime
#print axioms fifth_trace
#print axioms fifth_third
#print axioms sixth_fifth

end Andreev.Nonprime
