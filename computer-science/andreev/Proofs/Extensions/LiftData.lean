import LiftPowers

namespace Andreev.Nonprime

/-- Internal scale. The cube clause records both ways of meeting the row budget. -/
structure Budget (p h s k : ℕ) (t : ℝ) : Prop where
  hp : 2 ≤ p
  hh : 2 ≤ h
  hs : 2 ≤ s
  size : (s : ℝ) * Real.logb 2 ((p^h : ℕ) : ℝ) ≤ t
  low : 2^70 * t ≤ k
  wide : 2^70 * t ≤ root 3 (p^h)
  gap : 2^70 * t * min (t^2) (root 5 (p^h)) ≤ (↑(p^h : ℕ) : ℝ) - k
  cube : h = 3 → 2 * t ≤ root 6 (p^h) ∨
    2^70 * t * min (t^2) (root 3 (p^h)) ≤ (↑(p^h : ℕ) : ℝ) - k

variable {p h s k : ℕ} {t : ℝ}

theorem Budget.order (b : Budget p h s k t) : 2 ≤ p^h :=
  b.hp.trans (Nat.le_self_pow (by have := b.hh; omega) _)

theorem Budget.log (b : Budget p h s k t) : 2 ≤ Real.logb 2 ((p^h : ℕ) : ℝ) :=
  le_trans (by exact_mod_cast b.hh) (third_log b.hp)

theorem Budget.positive (b : Budget p h s k t) : 1 ≤ t := by
  have two : (2 : ℝ) ≤ s := by exact_mod_cast b.hs
  exact le_trans (by norm_num : (1 : ℝ) ≤ 2*2)
    ((mul_le_mul two b.log (by norm_num) (by positivity)).trans b.size)

theorem Budget.basic_gap (b : Budget p h s k t) : 2^70 * t ≤ (↑(p^h : ℕ) : ℝ) - k := by
  have one := b.positive
  have many := one_le_root 5 (show 1 ≤ p^h by have := b.order; omega)
  have := le_min (show 1 ≤ t^2 by nlinarith) many
  exact (le_mul_of_one_le_right (by positivity) this).trans b.gap

#print axioms Budget
#print axioms Budget.order
#print axioms Budget.log
#print axioms Budget.positive
#print axioms Budget.basic_gap

end Andreev.Nonprime
