import CostFamily
import CostLog

namespace Andreev.Cost

open DG285.ProgramCost

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
  {S : Finset K} {s k : ℕ} {T : Table S s}

theorem finite_switch {L t w : ℕ} (hu : Universal T k) (hw : 0 < w)
    (room : L + t*w + 1 + L*(t+1) ≤ s) :
    (L : ℝ) * t * Real.logb 2 w ≤ S.card := by
  obtain ⟨f⟩ := choice_family hu room
  exact choice_log hw (by rw [← choice_card]; exact f.card_le_program_pow)

theorem finite_gap (hu : Universal T k) (hs : 2 ≤ s)
    (hk : k < Fintype.card K) (hc : Covering T) (hr : UniqueReadout T k) :
    (S.card : ℝ) * (1 - 1 / Real.logb 2 (Fintype.card K)) ≤
      (Fintype.card K : ℝ) - k - 1 := by
  have hq : s ≤ Fintype.card K := by
    simpa using Fintype.card_le_of_injective T.dataAddress T.dataAddress.injective
  obtain ⟨c, he⟩ := start_true 0
  obtain ⟨u, h⟩ := hu c (by omega) (Nat.zero_le _)
  obtain ⟨f, hf⟩ := (h (fun _ => false)).mpr ⟨he _, fun _ _ => rfl⟩
  exact switch_log (hs.trans hq) hk (covering_switch_bound T hc hk hr u _ f hf)

#print axioms finite_switch
#print axioms finite_gap

end Andreev.Cost
