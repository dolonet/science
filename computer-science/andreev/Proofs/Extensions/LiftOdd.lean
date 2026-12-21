import LiftData

namespace Andreev.Nonprime

theorem Budget.odd {p h s k : ℕ} {t : ℝ} (b : Budget p h s k t)
    (mode : h = 2 ∨ h = 4) :
    ∃ a : ℕ, (a = 1 ∨ a = 2) ∧ h = a*2 ∧ 2^67*s ≤ p^a ∧
      1600000*s ≤ k ∧ 1600000*s ≤ p^h-k := by
  have hs : (s : ℝ) ≤ t :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [b.log])).trans b.size
  have scale : (2 : ℝ)^70 * s ≤ 2^70 * t :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have room : (1600000 : ℝ) * s ≤ 2^70 * t :=
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)).trans scale
  have low : 1600000*s ≤ k := by exact_mod_cast room.trans b.low
  have gap : 1600000*s ≤ p^h-k := by
    have ample := room.trans b.basic_gap
    have castGap : (1600000 : ℝ) * s + k ≤ (↑(p^h : ℕ) : ℝ) :=
      le_sub_iff_add_le.mp ample
    have natGap : 1600000*s + k ≤ p^h := by exact_mod_cast castGap
    omega
  have wide : (2 : ℝ)^67 * s ≤ Real.sqrt ((p^h : ℕ) : ℝ) :=
    ((mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)).trans scale).trans
      (b.wide.trans (third_le_sqrt (by have := b.order; omega)))
  obtain ⟨a, ha, he⟩ : ∃ a : ℕ, (a = 1 ∨ a = 2) ∧ h = a*2 := by
    rcases mode with rfl | rfl
    · exact ⟨1, Or.inl rfl, rfl⟩
    · exact ⟨2, Or.inr rfl, rfl⟩
  have sq : Real.sqrt ((p^h : ℕ) : ℝ) = ((p^a : ℕ) : ℝ) := by
    rw [he, pow_mul, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [sq] at wide
  exact ⟨a, ha, he, by exact_mod_cast wide, low, gap⟩

#print axioms Andreev.Nonprime.Budget.odd

end Andreev.Nonprime
