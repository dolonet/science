import Grid.ClosedGraphPair

/-! Complete evaluation of the graph edge predicate on the physical
registers. Both zero-label cases use the same source convention. -/
namespace Grid.Closed.Graph
open Register Code Macro LogGraph

def checkTouched : List Slot :=
  21::(decodeTouched false ++ decodeTouched true ++ sinkTouched ++ pairTouched)

private def finishSink (M : LogGraph.Machine q a) : Program :=
  commands ((List.finRange q).map (sinkRow M))

private def finishPair (M : LogGraph.Machine q a) : Program :=
  decode (fieldBank true) 18 ≫ₛ localPair M

private def checkSource (M : LogGraph.Machine q a) : Program :=
  decode (fieldBank false) 17 ≫ₛ ifZero 18 (finishSink M) (finishPair M)

private theorem test_decoded (b : Bool) (v z : Values 96) (f : z 92 < 2)
    (hK : ∀ j, j ∉ decodeTouched b → z j = v j) (hv : TransitionFlags v) : TransitionFlags z := by
  have keep (j : Slot) (h : j ∉ decodeTouched false) (h' : j ∉ decodeTouched true) : z j = v j := by
    cases b
    · exact hK j h
    · exact hK j h'
  exact ⟨(keep 21 (by decide) (by decide)).symm ▸ hv.1,
    (keep 23 (by decide) (by decide)).symm ▸ hv.2.1,
    (keep 40 (by decide) (by decide)).symm ▸ hv.2.2.1,
    (keep 41 (by decide) (by decide)).symm ▸ hv.2.2.2.1,f⟩

private theorem layout_decoded (M : LogGraph.Machine q a) (n : ℕ) (b : Bool) (v z : Values 96)
    (hK : ∀ j, j ∉ decodeTouched b → z j = v j) (hv : PairRegisters M n v) : PairRegisters M n z := by
  have keep (j : Slot) (h : j ∉ decodeTouched false) (h' : j ∉ decodeTouched true) : z j = v j := by
    cases b
    · exact hK j h
    · exact hK j h'
  simpa only [PairRegisters,Radices,keep 5 (by decide) (by decide),keep 6 (by decide) (by decide),
    keep 7 (by decide) (by decide),keep 8 (by decide) (by decide),keep 9 (by decide) (by decide),
    keep 2 (by decide) (by decide)] using hv

private theorem outFlags_sink (v z : Values 96) (hK : ∀ j, j ∉ sinkTouched → z j = v j)
    (h21 : z 21 < 2) (h40 : z 40 < 2) (hv : TransitionFlags v) : TransitionFlags z :=
  ⟨h21,(hK 23 (by decide)).symm ▸ hv.2.1,h40,
    (hK 41 (by decide)).symm ▸ hv.2.2.2.1,(hK 92 (by decide)).symm ▸ hv.2.2.2.2⟩

private theorem keeps {j : Slot} (h : j ∉ checkTouched) :
    j ≠ 21 ∧ j ∉ decodeTouched false ∧ j ∉ decodeTouched true ∧ j ∉ sinkTouched ∧ j ∉ pairTouched := by
  simpa only [checkTouched,List.mem_cons,List.mem_append,not_or,and_assoc] using h

theorem check_changes (M : LogGraph.Machine q a) (bits : List Bool) (w : ℕ)
    (v : Values 96) (hv : Fits v w) (hw : 0 < w) (cap : PairCapacity M bits.length w)
    (layout : PairRegisters M bits.length v) (flags : TransitionFlags v)
    (x y : Fin (vertexCount M bits.length)) (hx : v 17 = x.val) (hy : v 18 = y.val) :
    ∃ z, Fits z w ∧ TransitionFlags z ∧ z 21 = (checkPair M bits.get x y).toNat ∧
      (∀ j, j ∉ checkTouched → z j = v j) ∧ Changes (check M) (.start bits) w v [] z := by
  let src := Grid.Closed.Tape.start bits
  let a := Function.update v 21 0
  have ha := updates_fit hv 21 0 (Nat.two_pow_pos w)
  have hA := setPred_changes src w v 21 false hw hv flags.1
  have hAF : TransitionFlags a := by
    simpa [TransitionFlags,a] using flags.2
  have hAL : PairRegisters M bits.length a := by simpa [PairRegisters,Radices,a] using layout
  have hX : a 17 = x.val := by simpa [a] using hx
  have hY : a 18 = y.val := by simpa [a] using hy
  have hSaved (j : Slot) (hj : j ∉ checkTouched) : a j = v j := by
    simp [a,(keeps hj).1]
  change ∃ z, Fits z w ∧ TransitionFlags z ∧ z 21 = (checkPair M bits.get x y).toNat ∧
      (∀ j, j ∉ checkTouched → z j = v j) ∧
      Changes (setPred 21 false ≫ₛ ifZero 17 .skip (checkSource M)) src w v [] z
  cases x using Fin.cases with
  | zero =>
    have hz : a 17 = 0 := hX
    refine ⟨a,ha,hAF,by simp [a,checkPair,decodeRaw],hSaved,hA.seq ?_⟩
    exact ifZero_changes src w a ha _ _ _ (by rw [hz,if_pos rfl]; exact .skip _)
  | succ x =>
    let r := (rawEquiv M bits.length).symm x
    have hX' : a 17 = x.val+1 := hX
    have h0 : a 17 ≠ 0 := by omega
    obtain ⟨d,hd,hd92,hdR,hdK,hdE⟩ :=
      labelled_decode_changes M bits.length src w a ha hw hAL.1 hAF.2.2.2.2 false 17 x hX'
    have hDF := test_decoded false a d hd92 hdK hAF
    have hDL := layout_decoded M bits.length false a d hdK hAL
    have hDY : d 18 = y.val := (hdK 18 (by decide)).trans hY
    have hD21 : d 21 = 0 := by rw [hdK 21 (by decide)]; simp [a]
    cases y using Fin.cases with
    | zero =>
      obtain ⟨z,hz,hz40,hz21,hzK,hzE⟩ := sink_rows M (List.finRange q) src w hw d hd cap.1 hDF.2.2.1 false hD21
      have hh := sink_rows_meaning M d r.1 hdR.1
      have he : z 21 = (decide (r.1 ∈ M.accepting)).toNat := by simpa only [Bool.false_or,hh] using hz21
      refine ⟨z,hz,outFlags_sink d z hzK (he.symm ▸ flag_lt_two _) hz40 hDF,he,?_,hA.seq ?_⟩
      · intro j hj
        exact (hzK j (keeps hj).2.2.2.1).trans ((hdK j (keeps hj).2.1).trans (hSaved j hj))
      · apply ifZero_changes src w a ha
        rw [if_neg h0]
        apply Eval.seq hdE
        exact ifZero_changes src w d hd _ _ _ (by rw [show d 18 = 0 from hDY,if_pos rfl]; exact hzE)
    | succ y =>
      have hY' : d 18 = y.val+1 := hDY
      have h1 : d 18 ≠ 0 := by omega
      obtain ⟨e,he,he92,heT,heK,heE⟩ :=
        labelled_decode_changes M bits.length src w d hd hw hDL.1 hd92 true 18 y hY'
      have hEF := test_decoded true d e he92 heK hDF
      have hEL := layout_decoded M bits.length true d e heK hDL
      have hER : RegistersFor e (fieldBank false) r :=
        ⟨(heK 26 (by decide)).trans hdR.1,(heK 27 (by decide)).trans hdR.2.1,
          (heK 28 (by decide)).trans hdR.2.2.1,(heK 29 (by decide)).trans hdR.2.2.2⟩
      have hE21 : e 21 = 0 := (heK 21 (by decide)).trans hD21
      obtain ⟨z,hz,hzF,hz21,hzK,hzE⟩ := local_pair_changes M bits w e he hw cap hEL hEF hE21 r _ hER heT
      refine ⟨z,hz,hzF,hz21,?_,hA.seq ?_⟩
      · intro j hj
        have h := keeps hj
        exact (hzK j h.2.2.2.2).trans ((heK j h.2.2.1).trans ((hdK j h.2.1).trans (hSaved j hj)))
      · apply ifZero_changes src w a ha
        rw [if_neg h0]
        apply Eval.seq hdE
        exact ifZero_changes src w d hd _ _ _ (by rw [if_neg h1]; exact heE.seq hzE)

end Grid.Closed.Graph
