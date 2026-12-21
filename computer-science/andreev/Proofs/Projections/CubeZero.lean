import CubeDegree

namespace Andreev.Modular

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K]

/-- On the lower layers, the matrix of square-free monomials is triangular. -/
theorem series_unique {c : Finset I → K} {d : ℕ} (support : ∀ s, d < s.card → c s = 0)
    (small : ∀ x : Finset I, x.card ≤ d → series c x = 0) : ∀ s, c s = 0 := by
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.card ≤ d
    · have he := small s h
      rw [series, Finset.sum_eq_single s] at he
      · simpa [piece] using he
      · intro t _ ht
        by_cases sub : t ⊆ s
        · have hz := ih t (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ht⟩)
          rw [hz, zero_mul]
        · simp [piece,sub]
      · simp
    · exact support s (lt_of_not_ge h)

theorem Represents.zero {d : ℕ} {f : Finset I → K} (h : Represents d f)
    (small : ∀ x : Finset I, x.card ≤ d → f x = 0) : ∀ s, f s = 0 := by
  obtain ⟨c,sup,rfl⟩ := h
  have he := series_unique sup small
  intro s
  simp [series, he]

#print axioms series_unique
#print axioms Represents.zero

end Andreev.Modular
