import LogEight
import LogEighteen
import RankedZero
import Consequences

namespace Andreev.Cost

open DG285.ProgramCost DG285.Plane

/-- Singleton labels at switches. Coverage and data list size are unrestricted. -/
theorem singleton_eight (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {s k : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
      {S : Finset K} (T : Table S s), N ≤ s → Universal T k →
      k ≤ johnson (Fintype.card K) →
      (∀ z b, ((T.switchAvailable z).filter (fun a => T.label z a = b)).card ≤ 1) →
      (8-ε)*(s:ℝ)^2*(Real.logb 2 s)^3 ≤ (Fintype.card K:ℝ) := by
  obtain ⟨δ,hd,N,lower⟩ := eight_gap ε he
  obtain ⟨M,count⟩ := switch_cost δ hd
  refine ⟨max N M,?_⟩
  intro s k K _ _ _ S T hs hu cap width
  obtain ⟨hn,hm⟩ := max_le_iff.mp hs
  have sq : s ≤ Fintype.card K := by
    simpa using Fintype.card_le_of_injective T.dataAddress T.dataAddress.injective
  apply lower hn sq cap
  have h := count T hm hu (le_refl 1) width
  simpa only [Nat.cast_one, mul_one, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] using h

/-- The parameter η makes the small zero-label product hypothesis uniform. -/
theorem data_eighteen (ε : ℝ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {s k : ℕ} {K : Type*} [Field K] [Fintype K]
      [DecidableEq K] {S : Finset K} (T : Table S s), N ≤ s → Universal T k →
      k ≤ johnson (Fintype.card K) →
      Real.logb 2 (dataVolume T (fun _ => false)) ≤ η*s*Real.logb 2 s →
      (18-ε)*(s:ℝ)^2*Real.logb 2 s ≤ (Fintype.card K:ℝ) := by
  obtain ⟨δ,hd,N,lower⟩ := eighteen_gap ε he
  have half : 0 < δ/2 := by positivity
  obtain ⟨M,hM,count⟩ := large_zero _ half
  refine ⟨δ/2,half,max N M,?_⟩
  intro s k K _ _ _ S T hs hu cap low
  obtain ⟨hn,hm⟩ := max_le_iff.mp hs
  have sq : s ≤ Fintype.card K := by
    simpa using Fintype.card_le_of_injective T.dataAddress T.dataAddress.injective
  have hq := (hM.trans hm).trans sq
  have hk := cap.trans_lt (DG29.NW.cutoff_lt hq)
  obtain ⟨L,t,w,f,hf,pos,large⟩ := count hm hu
  have mass := Family.card_le_dataVolume_mul_field_pow f hk
  have vol := dataVolume_pos f pos hk
  have qr : 0 < (Fintype.card K : ℝ) := by exact_mod_cast (show 0 < Fintype.card K by omega)
  have vr : 0 < (dataVolume T f.commonInput : ℝ) := by exact_mod_cast vol
  have bound := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by exact_mod_cast pos : 0 < (Fintype.card (Choice L t w) : ℝ)) (Nat.cast_le.mpr mass)
  rw [Nat.cast_mul, Nat.cast_pow, Real.logb_mul vr.ne' (pow_pos qr _).ne',
    Real.logb_pow qr, hf] at bound
  apply lower hn sq cap
  linarith only [large,bound,low]

#print axioms singleton_eight
#print axioms data_eighteen

end Andreev.Cost
