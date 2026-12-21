import RankedPower
import RankedZero

namespace Andreev.Cost

open DG285.ProgramCost

/-- At linear cap the exceptional switches below a fixed power of s
are bounded in number, with a tighter count for small data lists. -/
theorem wide_switches :
    ∃ N : ℕ, ∀ {s k C : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
      {S : Finset K} (T : Table S s), N ≤ s → Universal T k → k < Fintype.card K →
      k+1 ≤ C*s →
      let narrow := Finset.univ.filter (fun z : ↥S => (T.switchAvailable z).card^(2*C) < s)
      narrow.card ≤ k ∧
        (Real.logb 2 (dataVolume T (fun _ => false)) ≤ (s:ℝ)*Real.logb 2 s / 4 →
          s ≤ k ∧ narrow.card ≤ k-s) := by
  obtain ⟨N,hN,big⟩ := large_zero (1/4) (by norm_num)
  refine ⟨N,?_⟩
  intro s k C K _ _ _ S T hs hu hk hC narrow
  have two := hN.trans hs
  have pos : 0 < C := Nat.pos_of_ne_zero (fun e => by simp [e] at hC)
  obtain ⟨L,t,w,f,hf,hm,hlog⟩ := big hs hu
  let M := Fintype.card (Choice L t w)
  have nonneg : 0 ≤ (s:ℝ)*Real.logb 2 s :=
    mul_nonneg (Nat.cast_nonneg _) (Real.logb_pos (by norm_num : (1:ℝ)<2)
      (by exact_mod_cast (show 1 < s from two))).le
  have large : (s:ℝ)*Real.logb 2 s ≤ 2*(Real.logb 2 M - Real.logb 2 (1:ℕ)) := by
    change (s:ℝ)*Real.logb 2 s ≤ 2*(Real.logb 2 M - Real.logb 2 (↑(1:ℕ) : ℝ))
    simp only [Nat.cast_one, Real.logb_one]
    dsimp only [M]
    linarith only [hlog,nonneg]
  constructor
  · refine le_trans (Finset.card_le_card ?_) (Family.card_narrow_switches_le f)
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    exact lt_of_not_ge (fun h => (Finset.mem_filter.mp hz).2.not_le
      (power_width two (by decide : 0 < 1) pos hm hC large (by simpa using h)))
  · intro small
    rw [← hf] at small
    have vol := dataVolume_pos f hm hk
    have larger : (s:ℝ)*Real.logb 2 s ≤
        2*(Real.logb 2 M - Real.logb 2 (dataVolume T f.commonInput)) := by
      dsimp only [M]
      linarith only [hlog,small]
    have sk := Family.input_count_le_of_dataVolume_lt_card f (volume_lt two vol hm larger)
    refine ⟨sk,le_trans (Finset.card_le_card ?_)
      (Family.card_narrow_switches_with_data_le f sk)⟩
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    exact lt_of_not_ge (fun h => (Finset.mem_filter.mp hz).2.not_le
      (power_width two vol pos hm (le_trans (Nat.sub_le (k+1) s) hC) larger h))

#print axioms wide_switches

end Andreev.Cost
