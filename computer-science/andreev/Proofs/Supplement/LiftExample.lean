import LiftFraction
import LiftCeil
import LiftMargin

namespace Andreev.Nonprime

open Andreev.Bit

/-- A single constant suffices even for the fifth-root option on cubes.
The second implication records the smaller ninth-root window. -/
theorem cube_window {C c : ℝ} (pos : 0 < C) (short : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ ∀ {q : ℕ}, 8 ≤ q → ∀ (h : ℕ) {L : ℝ},
      (L ≤ a * (q : ℝ) ^ (2/15 : ℝ) → Margin C c q h (cubeCap q) L) ∧
      (L ≤ a * root 9 q → Margin C c q h (cubeCap q) L) := by
  let a := min (1/C) c
  have ha : 0 < a := lt_min (by positivity) short
  refine ⟨a, ha, ?_⟩
  intro q hq h L
  have qone : 1 ≤ q := by omega
  obtain ⟨nine, six, eq⟩ := fractions qone
  obtain ⟨lo, hi⟩ := ceil_room hq
  have useFifth (size : L ≤ a * (q : ℝ) ^ (2/15 : ℝ)) : Margin C c q h (cubeCap q) L := by
    have low : C*L ≤ (q : ℝ) ^ (2/15 : ℝ) := by
      have h := size.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
      rw [one_div, inv_mul_eq_div] at h
      simpa only [mul_comm] using (le_div_iff pos).mp h
    have base := low.trans (six.trans (root_le (e := 3) qone (by decide) (by decide)))
    refine ⟨le_min (base.trans lo) base, Or.inr ⟨Or.inr ?_,?_⟩⟩
    · exact size.trans (mul_le_mul (min_le_right _ _) six (by positivity) short.le)
    · exact (mul_le_mul low (min_le_right _ _)
        (le_min (sq_nonneg L) (root_nonneg _ _)) (by positivity)).trans (eq.le.trans hi)
  exact ⟨useFifth, fun small => useFifth (small.trans (mul_le_mul_of_nonneg_left nine ha.le))⟩

#print axioms cube_window

end Andreev.Nonprime
