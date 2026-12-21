import CostCommon
import CostGrowth
import SingleCatalogue
import CompactUniversal
import TraceReal

namespace Andreev.Cost

open DG285.Plane Andreev.Bit

/-- Singleton data and switch lists at the Johnson cutoff, with the field
chosen for the circuit size and the catalogue shared across all programs. -/
theorem single_order :
    ∃ D B N : ℕ, 0 < D ∧ ∀ s : ℕ, N ≤ s →
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (b : ℕ)
        (t : Catalogue K (johnson (Fintype.card K)) s b B),
        (Fintype.card K : ℝ) ≤ D * (s : ℝ)^2 * (Real.logb 2 s)^3 ∧
        (s : ℝ) * Real.logb 2 s ≤ b ∧ (b : ℝ) ≤ 20480 * s * Real.logb 2 s ∧
        t.SingleData ∧ t.SingleSwitches := by
  obtain ⟨u⟩ := Compact.family
  obtain ⟨B,hB⟩ := Compact.linear
  obtain ⟨D₀, _, hD₀, common⟩ := common_order
  refine ⟨D₀ * (12 * u.factor^2 + 1), B, D₀ + 2 * u.factor + 2,
    Nat.mul_pos hD₀ (by positivity), ?_⟩
  intro s hs
  have two : 2 ≤ s := by omega
  let size : CircuitSize := ⟨s, two⟩
  have hD : D₀ ≤ u.gates size := Nat.le_trans (by omega : D₀ ≤ s) (u.lower size)
  obtain ⟨K, field, finite, _, fieldBound, allSingle, _⟩ := common (u.gates size) hD
  obtain ⟨w, one⟩ := allSingle (u.circuit size) (Nat.le_refl _)
  obtain ⟨t, data, switches⟩ := prefix_catalogue Compact.familyCount u.gates B
    u.circuit ToProgram.compactBits u.realizes size (u.fixed hB size) w one
  obtain ⟨countLow, countHigh⟩ := trace_real_count two (Compact.familyCount_lower size)
    ((Compact.familyCount_upper size).trans (Nat.mul_le_mul_right _ (by decide)))
  refine ⟨K, field, finite, Compact.familyCount size, t, ?_, countLow, countHigh, data, switches⟩
  have growth := size_growth size u.factor (u.gates size) (show 2 * u.factor ≤ s by omega)
    (u.lower size) (u.size size) (u.realGateBound size)
  change (u.gates size : ℝ)^2 * Real.logb 2 (u.gates size) ≤
    12 * (u.factor : ℝ)^2 * (s : ℝ)^2 * (Real.logb 2 s)^3 at growth
  have logNonneg : 0 ≤ Real.logb 2 (s : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ s by omega))
  calc
    _ ≤ (D₀ : ℝ) * (u.gates size : ℝ)^2 * Real.logb 2 (u.gates size) := fieldBound
    _ = (D₀ : ℝ) * ((u.gates size : ℝ)^2 * Real.logb 2 (u.gates size)) := by ring
    _ ≤ (D₀ : ℝ) * (12 * (u.factor : ℝ)^2 * (s : ℝ)^2 * (Real.logb 2 s)^3) :=
      mul_le_mul_of_nonneg_left growth (by positivity)
    _ ≤ _ := by
      push_cast
      nlinarith [mul_nonneg (sq_nonneg (s : ℝ)) (pow_nonneg logNonneg 3),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) D₀)
          (mul_nonneg (sq_nonneg (s : ℝ)) (pow_nonneg logNonneg 3))]

#print axioms Andreev.Cost.single_order

end Andreev.Cost
