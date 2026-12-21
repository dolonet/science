import LiftCube

namespace Andreev.Nonprime

theorem Budget.matrix_gap {p h s k : ℕ} {t : ℝ} (b : Budget p h s k t)
    (other : h = 3 ∨ 5 ≤ h) (fit : h*s^2 ≤ p) : 2*s^2 + 1 ≤ p^h-k := by
  obtain ⟨U, rows, gap⟩ := b.rows other
  have one := b.positive
  have hs : (s : ℝ) ≤ t :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [b.log])).trans b.size
  have square : (s : ℝ)^2 ≤ t^2 := pow_le_pow_left (Nat.cast_nonneg _) hs 2
  have toSquare : (s : ℝ)^2 ≤ t * min (t^2) U := by
    rcases rows with ⟨prime_le, _⟩ | ⟨_, scale_le⟩
    · have fitSquare : s^2 ≤ p :=
        (Nat.le_mul_of_pos_left _ (by have := b.hh; omega)).trans fit
      have squareToPrime : (s : ℝ)^2 ≤ p := by exact_mod_cast fitSquare
      have squareToMin := le_min square (squareToPrime.trans prime_le)
      exact squareToMin.trans (le_mul_of_one_le_left ((sq_nonneg _).trans squareToMin) one)
    · have tToMin : t ≤ min (t^2) U := le_min (by nlinarith) scale_le
      exact square.trans (by simpa [pow_two] using
        mul_le_mul_of_nonneg_left tToMin (show 0 ≤ t by linarith))
  have room : (2 : ℝ) * (s : ℝ)^2 + 1 ≤ (↑(p^h : ℕ) : ℝ) - k := by
    have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast b.hs
    calc
      _ ≤ (2 : ℝ)^70 * (s : ℝ)^2 := by nlinarith
      _ ≤ 2^70 * (t * min (t^2) U) := mul_le_mul_of_nonneg_left toSquare (by positivity)
      _ ≤ _ := by simpa only [mul_assoc] using gap
  have castRoom : (2 : ℝ) * (s : ℝ)^2 + 1 + k ≤ (↑(p^h : ℕ) : ℝ) :=
    le_sub_iff_add_le.mp room
  have natRoom : 2*s^2 + 1 + k ≤ p^h := by exact_mod_cast castRoom
  omega

#print axioms Andreev.Nonprime.Budget.matrix_gap

end Andreev.Nonprime
