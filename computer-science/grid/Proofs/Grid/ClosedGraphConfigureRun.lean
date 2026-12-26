import Grid.ClosedGraphConfigure
import Grid.ClosedSeqView

/-! Initialise all graph-dependent registers and retain the untouched
registers used by subsequent scans. -/
namespace Grid.Closed.Graph
open Register Code Macro LogGraph

def configureTouched : List Slot := graphParamTouched ++ blankTouched ++ mathScratch ++ [13]

private theorem configured_keep {j : Slot} (hj : j ∉ configureTouched) :
    j ∉ graphParamTouched ∧ j ∉ blankTouched ∧ j ∉ mathScratch ∧ j ≠ 13 := by
  simpa only [configureTouched,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or,and_assoc] using hj

private theorem keep_params {v u : Values 96} (h : ∀ j, j ∉ blankTouched → u j = v j)
    (M : LogGraph.Machine q a) (n : ℕ) (hv : BeforeBlank M n v) :
    PairRegisters M n u ∧ u 10 = vertexCount M n ∧ u 11 = vertexCount M n+3 ∧ u 12 = vertexCount M n+2 := by
  rw [PairRegisters,Radices]
  obtain ⟨⟨⟨h5,h6,h7,h8,h9⟩,h2⟩,h10,h11,h12,_⟩ := hv
  exact ⟨⟨⟨(h 5 (by decide)).trans h5,(h 6 (by decide)).trans h6,(h 7 (by decide)).trans h7,
    (h 8 (by decide)).trans h8,(h 9 (by decide)).trans h9⟩,(h 2 (by decide)).trans h2⟩,
    (h 10 (by decide)).trans h10,(h 11 (by decide)).trans h11,(h 12 (by decide)).trans h12⟩

theorem configure_changes (M : LogGraph.Machine q a) (bits : List Bool) (w : ℕ) (hw : 0 < w)
    (bounds : MainBounds M bits.length w) (v : Values 96) (hv : Fits v w) (hV : MainEq v (BootValues bits)) :
    ∃ z, Fits z w ∧ Configured M bits.length z ∧
      (∀ j, j ∉ configureTouched → z j = v j) ∧ Changes (configure M) (.start bits) w v [] z := by
  let src := Grid.Closed.Tape.start bits
  suffices H : ∃ z, (Fits z w ∧ Configured M bits.length z ∧
      (∀ j, j ∉ configureTouched → z j = v j)) ∧ Changes (configure M) src w v [] z by
    obtain ⟨z,⟨hz,hzC,hzK⟩,hzE⟩ := H
    exact ⟨z,hz,hzC,hzK,hzE⟩
  apply Assign.finish src w hw (graphParams M) (repeatPositive 47 blankStep ≫ₛ Assign.executable (graphStart M)) (fun z =>
    Fits z w ∧ Configured M bits.length z ∧ (∀ j, j ∉ configureTouched → z j = v j)) [] (BootValues bits)
    v hv hV (graphParams_fits M bits w bounds)
  intro u hu hU
  have setup := transfer_params M bits.length hU (graphParams_values M bits)
  have ⟨huR,_,_,_,huB,huC,huD⟩ := setup
  obtain ⟨b,hb,_,hb48,hbK,hbE⟩ := blank_repeat_changes src w u hu a M.blank.val (workSize M bits.length)
    huR.1.1 huB huC huD M.blank.isLt bounds.tape
  have ⟨hbR,hb10,hb11,hb12⟩ := keep_params hbK M bits.length setup
  obtain ⟨z,hz,hzM,hzE⟩ := Assign.execute src w hw (graphStart M) b b hb (fun _ _ => rfl)
    (graphStart_fits M bits.length w b bounds hbR.1.2.2.2.2 hb48)
  have hzKeep (j : Slot) (hB : j ∉ mathScratch) (h13 : j ≠ 13) (h46 : j ≠ 46) : z j = b j :=
    (hzM j hB).trans (graphStart_keep M b j h13 h46)
  have hz13 : z 13 = (startLabel M bits.length).val := (hzM 13 (by decide)).trans
    (graphStart_values M bits.length b hbR.1.2.2.2.2 hb48)
  have hzR : PairRegisters M bits.length z := by
    simpa only [PairRegisters,Radices,hzKeep 2 (by decide) (by decide) (by decide),
      hzKeep 5 (by decide) (by decide) (by decide),hzKeep 6 (by decide) (by decide) (by decide),
      hzKeep 7 (by decide) (by decide) (by decide),hzKeep 8 (by decide) (by decide) (by decide),
      hzKeep 9 (by decide) (by decide) (by decide)] using hbR
  refine ⟨z,⟨hz,⟨hzR,(hzKeep 10 (by decide) (by decide) (by decide)).trans hb10,
    (hzKeep 11 (by decide) (by decide) (by decide)).trans hb11,
    (hzKeep 12 (by decide) (by decide) (by decide)).trans hb12,hz13⟩,?_⟩,hbE.seq hzE⟩
  intro j hj
  obtain ⟨h₁,h₂,h₃,h₄⟩ := configured_keep hj
  have h46 : j ≠ 46 := fun e => h₁ (e.symm ▸ (by decide : (46 : Slot) ∈ graphParamTouched))
  exact (hzKeep j h₃ h₄ h46).trans ((hbK j h₂).trans
    ((hU j h₃).trans ((graphParams_keep M (BootValues bits) j h₁).trans (hV j h₃).symm)))

theorem setup_join (M : LogGraph.Machine q a) {s u v : Store 96} (ha : Eval setupLength s [] u)
    (hb : Eval (configure M) u [] v) : Eval (setup M) s [] v := by
  obtain ⟨s₁,h₁,h⟩ := ha.seq_empty
  obtain ⟨s₂,h₂,h⟩ := h.seq_empty
  obtain ⟨s₃,h₃,h⟩ := h.seq_empty
  obtain ⟨s₄,h₄,h₅⟩ := h.seq_empty
  exact h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq hb))))

end Grid.Closed.Graph
