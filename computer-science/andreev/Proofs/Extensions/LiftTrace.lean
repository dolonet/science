import LiftCube
import FixedRoom

namespace Andreev.Nonprime

theorem Budget.fixed {p h s k : ℕ} {t : ℝ} (b : Budget p h s k t) (other : h = 3 ∨ 5 ≤ h)
    (small : p < h*s^2) : (48504000000 : ℝ) * s * Real.logb 2 ((p^h : ℕ) : ℝ) ≤
      Andreev.Bit.fixedMargin p h k := by
  obtain ⟨U, rows, gap⟩ := b.rows other
  have traceU : (↑(h*p : ℕ) : ℝ) ≤ 6 * U := by
    rcases rows with ⟨_, bound⟩ | ⟨bound, _⟩
    · exact bound
    · exact (not_le_of_gt small bound).elim
  have traceSq : (↑(h*p : ℕ) : ℝ) ≤ t^2 := by
    have cap : h*p ≤ h^2*s^2 := by
      simpa only [pow_two, mul_assoc] using Nat.mul_le_mul_left h small.le
    exact (by exact_mod_cast cap : (↑(h*p : ℕ) : ℝ) ≤ ↑(h^2*s^2 : ℕ)).trans
      (scale_bounds b.hp b.hh b.hs b.size).2.2.2.2
  have trace : (↑(h*p : ℕ) : ℝ) ≤ 6 * min (t^2) U := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 6)]
    exact le_min (traceSq.trans (by nlinarith [sq_nonneg t])) traceU
  have ht : 0 ≤ t := le_trans (by norm_num) b.positive
  have ample : (48504000000 : ℝ) * s * Real.logb 2 ((p^h : ℕ) : ℝ) ≤
      (48504000000 : ℝ) * t := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left b.size (by norm_num)
  have size : (48504000000 : ℝ) * t ≤ 2^70 * t :=
    mul_le_mul_of_nonneg_right (by norm_num) ht
  have tracePos : (0 : ℝ) < ↑(h*p : ℕ) := by
    exact_mod_cast (Nat.mul_pos (by have := b.hh; omega) (by have := b.hp; omega))
  have gapRoom : (48504000000 : ℝ) * t ≤
      (((p^h : ℕ) : ℝ) - k) / ↑(h*p : ℕ) := by
    apply (le_div_iff tracePos).2
    calc
      _ ≤ ((48504000000 : ℝ) * t) * (6 * min (t^2) U) :=
        mul_le_mul_of_nonneg_left trace (by positivity)
      _ = ((6 * 48504000000 : ℝ) * t) * min (t^2) U := by ring
      _ ≤ 2^70 * t * min (t^2) U :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) ht)
          (by linarith [tracePos.le])
      _ ≤ _ := gap
  exact ample.trans (le_min (size.trans b.low)
    (le_min (size.trans (b.wide.trans (third_dimension b.hp other))) gapRoom))

#print axioms Andreev.Nonprime.Budget.fixed

end Andreev.Nonprime
