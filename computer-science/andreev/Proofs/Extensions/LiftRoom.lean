import LiftCube

namespace Andreev.Nonprime

variable {p h s k : ℕ} {t : ℝ}

theorem Budget.room (b : Budget p h s k t) :
    (48504000000 : ℝ) * s * Real.logb 2 ((p^h : ℕ) : ℝ) ≤
      min (k : ℝ) (Real.sqrt ((p^h : ℕ) : ℝ)) := by
  rw [mul_assoc]
  have many := b.positive
  refine le_trans (b := 2^70 * t) ?_
    (le_min b.low (b.wide.trans (third_le_sqrt (by have := b.order; omega))))
  exact (mul_le_mul_of_nonneg_left b.size (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by linarith))

theorem Budget.below (b : Budget p h s k t) : k < p^h := by
  have large := b.basic_gap
  exact_mod_cast (show (k : ℝ) < (↑(p^h : ℕ) : ℝ) by linarith [b.positive])

theorem Budget.fits (b : Budget p h s k t) : s ≤ p^h := by
  have ht := (scale_bounds b.hp b.hh b.hs b.size).2.1
  have small : (s : ℝ) ≤ k := by linarith [b.positive,b.low]
  exact le_trans (by exact_mod_cast small : s ≤ k) b.below.le

#print axioms Budget.room
#print axioms Budget.below
#print axioms Budget.fits

end Andreev.Nonprime
