import CostLimit

namespace Andreev.Cost

open DG285.ProgramCost

/-- Uniform in the field and the degree cap. The first bound does not
require coverage or uniqueness. Neither bound limits the data lists. -/
theorem trace_converse (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {s k : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
      {S : Finset K} (T : Table S s), N ≤ s → Universal T k →
      (1 - ε) * s * Real.logb 2 s ≤ S.card ∧
      (k < Fintype.card K → Covering T → UniqueReadout T k →
        (1 - ε) * s * Real.logb 2 s ≤ (Fintype.card K : ℝ) - k - 1) := by
  obtain ⟨N,hn,hN⟩ := choice_budget ε he
  refine ⟨N,?_⟩
  intro s k K _ _ _ S T hs hu
  have hq : s ≤ Fintype.card K := by
    simpa using Fintype.card_le_of_injective T.dataAddress T.dataAddress.injective
  obtain ⟨L,t,w,hw,room,lower,cost⟩ := hN s _ hs hq
  have bound := finite_switch hu hw room
  refine ⟨lower.trans bound, ?_⟩
  intro hk hc hr
  have hl : (1:ℝ) ≤ Real.logb 2 (Fintype.card K) := by
    have hc' : (2:ℝ) ≤ Fintype.card K := by exact_mod_cast ((hn.trans hs).trans hq)
    have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (by norm_num : (0:ℝ) < 2) hc'
    rwa [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at h
  have pos := zero_lt_one.trans_le hl
  have nonneg : 0 ≤ 1 - 1 / Real.logb 2 (Fintype.card K) :=
    sub_nonneg.mpr ((div_le_iff pos).mpr (by simpa using hl))
  exact cost.trans ((mul_le_mul_of_nonneg_right bound nonneg).trans
    (finite_gap hu (hn.trans hs) hk hc hr))

#print axioms trace_converse

end Andreev.Cost
