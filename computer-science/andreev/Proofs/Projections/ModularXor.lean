import ModularBound
import RatioGap
import SmallOrders

namespace Andreev.Modular

open Andreev.Network Andreev.VNP DG285.Plane

theorem xor_bound (d : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ {K G : Type} [Field K] [Fintype K] [Fintype G] {k : ℕ} (c : Net 2 (K × K) G),
        let q := Fintype.card K
        N ≤ q → (k = johnson q ∨ k = ⌊(q : ℝ) / Real.logb 2 q⌋₊) →
        c.depth ≤ d → c.Computes (ExistsGraph K k) →
        Real.exp ((q : ℝ)^η) ≤ Fintype.card G := by
  obtain ⟨η,hη,N,hN⟩ := modular_bound 2 d (θ := 1/3) (by norm_num)
  refine ⟨η,hη,max N (64^6),?_⟩
  intro K G _ _ _ k c q hq cap
  obtain ⟨h,hq'⟩ := max_le_iff.mp hq
  apply hN c h
  rcases cap with rfl|rfl
  · exact johnson_gap_of_large hq' le_rfl (johnson_range q ((by norm_num : 2 ≤ 64^6).trans hq')).2
  · exact ratio_gap_of_large ((by norm_num : 216 ≤ 64^6).trans hq')

#print axioms xor_bound

end Andreev.Modular
