import FlagLimit
import CostFloor
import CostLoss
import CostGap

namespace Andreev.Cost

open DG285.ProgramCost

/-- A common family is large enough both for the program bound and for
the loss from translations supported on the switches. -/
theorem choice_budget (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ s q : ℕ, N ≤ s → s ≤ q →
      ∃ L t w : ℕ, 0 < w ∧ L+t*w+1+L*(t+1) ≤ s ∧
        (1 - ε) * s * Real.logb 2 s ≤ (L : ℝ) * t * Real.logb 2 w ∧
        (1 - ε) * s * Real.logb 2 s ≤
          (L : ℝ) * t * Real.logb 2 w * (1 - 1 / Real.logb 2 q) := by
  obtain ⟨N,hn,hN⟩ := flag_limit ε he
  refine ⟨N,hn,?_⟩
  intro s q hs hq
  let t := ⌈Real.logb 2 (s : ℝ)⌉₊
  let L := s / (t+4)
  obtain ⟨hw,room,base,loss⟩ := hN s hs
  exact ⟨L,t,L/t,hw,room,base,loss q hq⟩

#print axioms choice_budget

end Andreev.Cost
