import CommonCatalogue
import UpperCatalogue
import CostWorst
import LowerCatalogue

namespace Andreev.Cost

open DG285.Plane Andreev.Network

/-- Matching bounds at the strict Johnson cutoff. The upper bounds
give one symbol per required label. The lower bounds allow any H ≥ 1,
with explicit dependence on H, and do not assume switch coverage. -/
theorem optimal_fields :
    (∃ D B : ℕ, 0 < D ∧ ∀ s : ℕ, D ≤ s →
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (b : ℕ)
        (t : Catalogue K (johnson (Fintype.card K)) s b B),
        (Fintype.card K : ℝ) ≤ D * (s : ℝ)^2 * Real.logb 2 s ∧
        AllSingle K (johnson (Fintype.card K)) s ∧
        (s : ℝ) * Real.logb 2 s ≤ b ∧ (b : ℝ) ≤ 20480 * s * Real.logb 2 s ∧
        t.SingleData ∧ ∀ j y, y ∈ t.lists j false ∨ y ∈ t.lists j true) ∧
    (∃ D B N : ℕ, 0 < D ∧ ∀ s : ℕ, N ≤ s →
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (b : ℕ)
        (t : Catalogue K (johnson (Fintype.card K)) s b B),
        (Fintype.card K : ℝ) ≤ D * (s : ℝ)^2 * (Real.logb 2 s)^3 ∧
        (s : ℝ) * Real.logb 2 s ≤ b ∧ (b : ℝ) ≤ 20480 * s * Real.logb 2 s ∧
        t.SingleData ∧ t.SingleSwitches) ∧
    (∀ s : ℕ, 64 ≤ s →
      ∃ n g : ℕ, g ≤ s ∧ ∃ c : RawCircuit n g,
        ∀ {K : Type} [Field K] [Fintype K] (T : ReadableTable K (johnson (Fintype.card K)) c.accepted)
          (H : ℕ), 1 ≤ H → (∀ i b, (T.symbols i b).card ≤ H) →
            (s : ℝ)^2 * Real.logb 2 s <
              32 * Fintype.card K * (Real.logb 2 ((2:ℝ) * H))^2) ∧
    (∃ N : ℕ, ∀ {s b B H : ℕ} {K : Type} [Field K] [Fintype K]
      (t : Catalogue K (johnson (Fintype.card K)) s b B),
      N ≤ s → 1 ≤ H →
      (s : ℝ) * Real.logb 2 s / 2 ≤ b ∧
      (t.DataWidth H → (s : ℝ)^2 * Real.logb 2 s <
        32 * Fintype.card K * (Real.logb 2 ((2:ℝ) * H))^2) ∧
      (t.SwitchWidth H → (s : ℝ)^2 * (Real.logb 2 s)^3 <
        4 * Fintype.card K * (Real.logb 2 ((2:ℝ) * H))^2)) :=
  ⟨shared_order, single_order, worst_case, catalogue_lower⟩

#print axioms optimal_fields

end Andreev.Cost
