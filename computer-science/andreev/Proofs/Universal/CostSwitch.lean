import CostWidth
import CostLimit

namespace Andreev.Cost

open DG285.ProgramCost

/-- The switch width alone can force a larger degree cap. -/
theorem switch_cost (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {s k H : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
      {S : Finset K} (T : Table S s), N ≤ s → Universal T k → 1 ≤ H →
      (∀ z b, ((T.switchAvailable z).filter (fun a => T.label z a = b)).card ≤ H) →
      (1 - ε) * s * Real.logb 2 s ≤ (k + 1 : ℝ) * Real.logb 2 ((2:ℝ) * H) := by
  obtain ⟨N,_,hN⟩ := choice_budget ε he
  refine ⟨N,?_⟩
  intro s k H K _ _ _ S T hs hu hH width
  obtain ⟨L,t,w,hw,room,lower,_⟩ := hN s s hs le_rfl
  obtain ⟨f⟩ := choice_family hu room
  have bound := f.card_le_switch_width_pow H hH width
  rw [choice_card] at bound
  exact lower.trans (width_log hH hw bound)

#print axioms switch_cost

end Andreev.Cost
