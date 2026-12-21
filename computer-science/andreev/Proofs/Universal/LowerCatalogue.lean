import CostLower
import CostMatch
import TraceConverse

namespace Andreev.Cost

open DG285.Plane

theorem catalogue_lower :
    ∃ N : ℕ, ∀ {s b B H : ℕ} {K : Type} [Field K] [Fintype K]
      (t : Catalogue K (johnson (Fintype.card K)) s b B),
      N ≤ s → 1 ≤ H →
      (s : ℝ) * Real.logb 2 s / 2 ≤ b ∧
      (t.DataWidth H → (s : ℝ)^2 * Real.logb 2 s <
        32 * Fintype.card K * (Real.logb 2 ((2:ℝ) * H))^2) ∧
      (t.SwitchWidth H → (s : ℝ)^2 * (Real.logb 2 s)^3 <
        4 * Fintype.card K * (Real.logb 2 ((2:ℝ) * H))^2) := by
  classical
  obtain ⟨Ntrace, htrace⟩ := trace_converse.{0} (1/2) (by norm_num)
  obtain ⟨Nswitch, hswitch⟩ := universal_switch_lower.{0}
  refine ⟨max 64 (max Ntrace Nswitch), ?_⟩
  intro s b B H K _ _ t hs hH
  obtain ⟨h64, hrest⟩ := max_le_iff.mp hs
  obtain ⟨ht, hw⟩ := max_le_iff.mp hrest
  have hb := (htrace t.asTable ht t.universal).1
  rw [t.positions_card] at hb
  refine ⟨?_, ?_, ?_⟩
  · convert hb using 1; ring
  · intro h
    exact universal_data_lower h64 hH t.asTable t.universal (h Catalogue.offSetting)
  · intro h
    exact hswitch t.asTable hw t.universal hH (t.list_width h)

#print axioms Andreev.Cost.catalogue_lower

end Andreev.Cost
