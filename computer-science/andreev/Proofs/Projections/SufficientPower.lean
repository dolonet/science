import ReciprocalGap
import DenseChoice

namespace Andreev.Cuts

theorem sufficient_power {q k : ℕ → ℕ} {α : ℝ} (pos : 0 < α) (half : α ≤ 1/2)
    (dense : DenseOrders q) (law : PowerGap q k α) (hk : ∀ i, k (q i) < q i)
    (ε : ℝ) (he : 0 < ε) :
    ∃ S : ℕ, ∀ s : ℕ, S ≤ s → ∃ i, (q i : ℝ) ≤ (s : ℝ)^(1/α+ε) ∧
      ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = q i → RealizesAll K (k (q i)) s := by
  obtain ⟨β, δ, hβ, hδ, hgap, hrecip⟩ := (reciprocal_gap pos he).1
  obtain ⟨B, bound⟩ := verifier_sufficient hβ hgap
    (show α - δ ≤ 1/2 by linarith)
  obtain ⟨N, margin⟩ := law δ hδ
  obtain ⟨C, hdense⟩ := dense
  obtain ⟨S, chooseOrder⟩ := dense_choice hdense hβ hrecip (max B N)
  refine ⟨max S 2, fun s hs => ?_⟩
  obtain ⟨i, hi, budget, cost⟩ := chooseOrder s ((le_max_left S 2).trans hs)
  refine ⟨i, cost, ?_⟩
  intro K _ _ hK
  apply bound K (k (q i)) s
  · rw [hK]
    exact hk i
  · rw [hK]
    exact (le_max_left B N).trans hi
  · exact (le_max_right S 2).trans hs
  · rw [hK]
    exact budget
  · rw [hK]
    exact (margin i ((le_max_right B N).trans hi)).1

end Andreev.Cuts

#print axioms Andreev.Cuts.sufficient_power
