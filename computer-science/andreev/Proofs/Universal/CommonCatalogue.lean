import CostCommon
import TraceCatalogue

namespace Andreev.Cost

open DG285.Plane

/-- The order bound for the first two rows, with exactly one symbol per
data label. The setting is chosen after all addresses and lists. -/
theorem shared_order :
    ∃ D B : ℕ, 0 < D ∧ ∀ s : ℕ, D ≤ s →
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (b : ℕ)
        (t : Catalogue K (johnson (Fintype.card K)) s b B),
        (Fintype.card K : ℝ) ≤ D * (s : ℝ)^2 * Real.logb 2 s ∧
        AllSingle K (johnson (Fintype.card K)) s ∧
        (s:ℝ) * Real.logb 2 s ≤ b ∧ (b:ℝ) ≤ 20480 * s * Real.logb 2 s ∧
        t.SingleData ∧ ∀ j y, y ∈ t.lists j false ∨ y ∈ t.lists j true := by
  obtain ⟨D,B,pos,order⟩ := common_order
  refine ⟨D,B,pos,?_⟩
  intro s hs
  obtain ⟨K,field,fin,alg,high,sep,r,small,lo,hi⟩ := order s hs
  obtain ⟨t,one,cover⟩ := trace_catalogue r small
  exact ⟨K,field,fin,_,t,high,sep,lo,hi,one,cover⟩

#print axioms shared_order

end Andreev.Cost
