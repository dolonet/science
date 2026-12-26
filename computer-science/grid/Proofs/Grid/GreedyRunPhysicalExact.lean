import Grid.GreedyRunPhysicalBranch

/-! Correctness of the entire finite stack controller on a valid input
under the optimizer specification. -/
namespace Grid.GreedyRun.Physical
open ApproxRun Complexity Control
open Stacks (Trace)

theorem stages_exact (cap : ℕ) (C : Catalogue) (M : BitMachine) (c d : ℕ) (full : Bool) (ε : ℝ)
    (HC : ExactOn cap C) (H : TemplateApprox full ε (ordinary M c d)) (T : Truth) :
    ∃ out, (machine cap C M).simulate (stageClock cap C c d T.bits.length)
      ((machine cap C M).init T.bits) = some out ∧
      (ordinaryTransfer cap C M c d T.bits).1 = some out := by
  obtain ⟨j,hj,h,HT,hV⟩ := Arity.arity_program cap T
  have HN : T.arity ≤ T.bits.length := by rw [T.full]; exact (Nat.lt_two_pow _).le
  have hJ : j ≤ arityClock T.bits.length := by unfold arityClock; omega
  have H₀ : Trace (machine cap C M) j ((machine cap C M).init T.bits)
      (computeState (count (Arity.done (Arity.capped cap T.arity))) h (Arity.work T.arity) []) :=
    count_lift cap C M HT
  by_cases hsmall : T.arity < cap
  · obtain ⟨answer,hanswer,_⟩ := HC T hsmall
    obtain ⟨k,hk,t,hT,hEnd,hOut⟩ := small_branch cap C M T h hsmall hV answer hanswer
    have Hk : j+k ≤ stageClock cap C c d T.bits.length := by dsimp only [stageClock]; omega
    have hZ := (H₀.append hT).result hEnd (stageClock cap C c d T.bits.length-(j+k))
    refine ⟨answer,by simpa only [Nat.add_sub_of_le Hk,hOut] using hZ,?_⟩
    rw [ordinaryTransfer,(readTruth_exact T.bits T).mpr rfl]
    change (runOrdinaryTruth cap C M c d T).1 = some answer
    simpa only [runOrdinaryTruth,if_pos hsmall] using hanswer
  · have hpos : 0 < (guardTable T).arity := by rw [guard_arity]; omega
    obtain ⟨bits,ts,hSource,hParse,_,_⟩ := H (guardTable T) hpos (Row.guardedOpt T.meaning full) (guard_best T full)
    change readTemplates (T.arity+2) bits = some ts at hParse
    obtain ⟨k,hk,t,hT,hEnd,hOut⟩ :=
      large_branch cap C M c d T h (Nat.le_of_not_gt hsmall) hV bits ts hSource hParse
    have Hk : j+k ≤ stageClock cap C c d T.bits.length := by dsimp only [stageClock]; omega
    have hZ := (H₀.append hT).result hEnd (stageClock cap C c d T.bits.length-(j+k))
    have HB := (readTemplates_count hParse).1.symm
    refine ⟨printed T.arity ts.length bits,by simpa only [Nat.add_sub_of_le Hk,hOut] using hZ,?_⟩
    rw [ordinaryTransfer,(readTruth_exact T.bits T).mpr rfl]
    change (runOrdinaryTruth cap C M c d T).1 = _
    simp only [runOrdinaryTruth,if_neg hsmall,guardMachine_table,hSource,extractMeter_value,
      writer_extract T.arity ts.length bits HB]

end Grid.GreedyRun.Physical
