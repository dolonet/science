import LiftScale
import LiftData
import LiftLow

namespace Andreev.Nonprime

variable {p h s k : ℕ} {t : ℝ}

/-- The exceptional short cube needs the matrix branch only. -/
theorem Budget.rows (b : Budget p h s k t) (other : h = 3 ∨ 5 ≤ h) :
    ∃ U : ℝ, (((p : ℝ) ≤ U ∧ (↑(h*p : ℕ) : ℝ) ≤ 6*U) ∨ (h*s^2 ≤ p ∧ t ≤ U)) ∧
      2^70 * t * min (t^2) U ≤ (↑(p^h : ℕ) : ℝ) - k := by
  rcases other with hc|hl
  · rcases b.cube hc with small|gap
    · refine ⟨root 5 (p^h), Or.inr ⟨?_,?_⟩, b.gap⟩
      · have ht := b.positive
        have sq := pow_le_pow_left (by positivity) small 2
        rw [sixth_square, hc, root_of_power p (by decide)] at sq
        have fit := (scale_bounds b.hp b.hh b.hs b.size).2.2.2.1
        exact_mod_cast (show (↑(h*s^2 : ℕ) : ℝ) ≤ p by nlinarith)
      · exact le_trans (by linarith [b.positive] : t ≤ root 6 (p^h)) (sixth_fifth b.hp h)
    · refine ⟨root 3 (p^h), Or.inl ?_,gap⟩
      rw [hc, root_of_power p (by decide)]
      push_cast
      exact ⟨le_rfl,by linarith [Nat.cast_nonneg (α := ℝ) p]⟩
  · exact ⟨root 5 (p^h), Or.inl ⟨fifth_prime b.hp hl,fifth_trace b.hp hl⟩,b.gap⟩

theorem Budget.matrix_low (b : Budget p h s k t) (large : p^h/3 < k) : h*s^2 ≤ k :=
  low_threshold b.positive (scale_bounds b.hp b.hh b.hs b.size).2.2.2.1
    (by linarith [b.positive,b.wide]) large

#print axioms Budget.rows
#print axioms Budget.matrix_low

end Andreev.Nonprime
