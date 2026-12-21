import LiftGrowth

namespace Andreev.Nonprime

/-- Either gap condition of the nonprime corollary, with the extra
size restriction for using the fifth root on cubes. -/
def Margin (C c : ℝ) (q h k : ℕ) (L : ℝ) : Prop :=
  C * L ≤ min (k : ℝ) (root 3 q) ∧
  (C * L * min (L^2) (root 3 q) ≤ (q : ℝ) - k ∨
    ((h ≠ 3 ∨ L ≤ c * root 6 q) ∧ C * L * min (L^2) (root 5 q) ≤ (q : ℝ) - k))

variable {p h s k : ℕ} {B L : ℝ}

theorem Margin.budget (hb : 1 ≤ B) (hp : 2 ≤ p) (hh : 2 ≤ h) (hs : 2 ≤ s)
    (size : (s : ℝ) * Real.logb 2 ((p^h : ℕ) : ℝ) ≤ B*L)
    (m : Margin (2^70 * B^3) (1/(2*B)) (p^h) h k L) :
    Budget p h s k (B*L) := by
  have ht := (mul_nonneg (Nat.cast_nonneg s)
    ((Nat.cast_nonneg h).trans (third_log hp (h := h)))).trans size
  have hl : 0 ≤ L := nonneg_of_mul_nonneg_right ht (by linarith : 0 < B)
  have both := le_min_iff.mp ((grow hb hl).trans m.1)
  refine ⟨hp, hh, hs, size, both.1, both.2, ?_, ?_⟩
  · apply (grow_min hb hl (root_nonneg _ _)).trans
    rcases m.2 with gap|gap
    · exact (mul_le_mul_of_nonneg_left (min_le_min le_rfl (fifth_third hp h))
        (by positivity)).trans gap
    · exact gap.2
  · intro hc
    rcases m.2 with gap|⟨mode,_⟩
    · exact Or.inr ((grow_min hb hl (root_nonneg _ _)).trans gap)
    · have small := mode.resolve_left (not_not.mpr hc)
      rw [one_div, inv_mul_eq_div] at small
      exact Or.inl (by linarith [(le_div_iff (by positivity : 0 < 2*B)).mp small])

#print axioms Margin
#print axioms Margin.budget

end Andreev.Nonprime
