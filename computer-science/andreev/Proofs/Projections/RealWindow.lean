import DegreeWindow

namespace Andreev.Network

/-- It also suffices to assume the window condition at real thresholds. -/
theorem real_window {order k : ℕ → ℕ} {A θ : ℝ} (a : 1 < A) (pos : 0 < θ) (small : θ < 1)
    (T : ℝ) (gap : ∀ t : ℝ, T ≤ t →
      ∃ j : ℕ, t ≤ (order j : ℝ) ∧ (order j : ℝ) ≤ t^A ∧
        (order j : ℝ)^θ ≤ min ((k (order j) : ℝ)+1) ((order j : ℝ)-k (order j))) :
    DegreeWindow order k := by
  obtain ⟨N, hN⟩ := exists_nat_ge T
  refine ⟨A, θ, a, pos, small, N, fun t ht => ?_⟩
  obtain ⟨j, low, high, room⟩ := gap t (hN.trans (by exact_mod_cast ht))
  exact ⟨j, by exact_mod_cast low, high, room⟩

#print axioms real_window

end Andreev.Network
