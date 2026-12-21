import EliminateWidth
import OptimalFields

namespace Andreev.Cost

open DG285.Plane

/-- Neither conclusion assumes a bound on the number of symbols in the data lists. -/
theorem arbitrary_data_lower :
    ∃ N : ℕ, ∀ {s b B : ℕ} {K : Type} [Field K] [Fintype K]
      (t : Catalogue K (johnson (Fintype.card K)) s b B),
      N ≤ s →
      (s : ℝ)^2 * Real.logb 2 s < 64 * Fintype.card K ∧
      ∀ H : ℕ, 1 ≤ H → t.SwitchWidth H →
      (s : ℝ)^2 * (Real.logb 2 s)^3 <
        4 * Fintype.card K * (Real.logb 2 ((2:ℝ) * H))^2 := by
  obtain ⟨N,lower⟩ := optimal_fields.2.2.2
  refine ⟨max 2 N,?_⟩
  intro s b B K _ _ t hs
  have large := (max_le_iff.mp hs).2
  have q : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have switches (H : ℕ) (pos : 1 ≤ H) := (lower t large pos).2.2
  have free : t.SwitchWidth (Fintype.card K) := fun j a => Finset.card_le_univ _
  exact ⟨eliminate_width (by omega) q (switches _ (by omega) free),switches⟩

#print axioms arbitrary_data_lower

end Andreev.Cost
