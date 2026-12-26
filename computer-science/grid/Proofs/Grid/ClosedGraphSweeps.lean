import Grid.ClosedGraphEdgeStep

/-! Replay the nested loops in lexicographic label order. Each inner
loop restarts its second label at zero and retains the first one. -/
namespace Grid.Closed.Graph
open Register Code Macro LogGraph Complexity.Stream

def anchorSlots : List Slot := baseSlots ++ [21,23,40,41,92]

def EdgeReady (M : LogGraph.Machine q a) (n : ℕ) (p : Bool) (k : ℕ) (v : Values 96) : Prop :=
  ReplayBase M n p k v ∧ TransitionFlags v

theorem anchors_preserved {M : LogGraph.Machine q a} {n : ℕ} {p : Bool} {k : ℕ} {v u : Values 96}
    (h : ∀ j ∈ anchorSlots, u j = v j) (hv : EdgeReady M n p k v) : EdgeReady M n p k u := by
  refine ⟨base_preserved (fun j hj => h j (List.mem_append.mpr (Or.inl hj))) hv.1,?_⟩
  simpa only [TransitionFlags,h 21 (by decide),h 23 (by decide),h 40 (by decide),h 41 (by decide),h 92 (by decide)] using hv.2

private def secondCompare : Comparison 96 := ⟨![20,93,94],by decide⟩
private instance (i : Slot) : Decidable (secondCompare.Other i) := by unfold secondCompare Comparison.Other; infer_instance

private def firstCompare : Comparison 96 := ⟨![19,93,94],by decide⟩
private instance (i : Slot) : Decidable (firstCompare.Other i) := by unfold firstCompare Comparison.Other; infer_instance

def secondLoop : ReplayLoop 96 := ⟨⟨18,10,secondCompare,by decide,by decide,by decide⟩,50,by decide,by decide⟩
def firstLoop : ReplayLoop 96 := ⟨⟨17,10,firstCompare,by decide,by decide,by decide⟩,50,by decide,by decide⟩

private instance (j : Slot) : Decidable (secondLoop.range.cmp.Other j) :=
  inferInstanceAs (Decidable (secondCompare.Other j))
private instance (j : Slot) : Decidable (firstLoop.range.cmp.Other j) :=
  inferInstanceAs (Decidable (firstCompare.Other j))

def secondSweep (M : LogGraph.Machine q a) (bits : List Bool) (i : ℕ) : List Record :=
  replayPrefix (edgeEvent M bits i) (vertexCount M bits.length)

def firstSweep (M : LogGraph.Machine q a) (bits : List Bool) : List Record :=
  replayPrefix (secondSweep M bits) (vertexCount M bits.length)

def sweepSecond (M : LogGraph.Machine q a) (p : Bool) : Program :=
  erase 18 ≫ₛ secondLoop.range.program (edgeStep M p)

def sweepFirst (M : LogGraph.Machine q a) (p : Bool) : Program :=
  erase 17 ≫ₛ firstLoop.range.program (sweepSecond M p)

private def Inner (M : LogGraph.Machine q a) (n : ℕ) (p : Bool) (k i : ℕ) (v : Values 96) : Prop :=
  EdgeReady M n p k v ∧ v 17 = i ∧ v 19 < 2

private def Outer (M : LogGraph.Machine q a) (n : ℕ) (p : Bool) (k : ℕ) (v : Values 96) : Prop :=
  EdgeReady M n p k v ∧ v 20 < 2

private theorem inner_stable (M : LogGraph.Machine q a) (n : ℕ) (p : Bool) (k i : ℕ) :
    secondLoop.range.Stable (fun _ => Inner M n p k i) := by
  intro _ v z h ⟨hA,h17,h19⟩
  have H : ∀ j : Slot, j ∈ anchorSlots → j ≠ secondLoop.range.cur ∧ secondLoop.range.cmp.Other j := by decide
  exact ⟨anchors_preserved (fun j hj => h j (H j hj).1 (H j hj).2) hA,
    (h 17 (by decide) (by decide)).trans h17,(h 19 (by decide) (by decide)).symm ▸ h19⟩

private theorem outer_stable (M : LogGraph.Machine q a) (n : ℕ) (p : Bool) (k : ℕ) :
    firstLoop.range.Stable (fun _ => Outer M n p k) := by
  intro _ v z h ⟨hA,h20⟩
  have H : ∀ j : Slot, j ∈ anchorSlots → j ≠ firstLoop.range.cur ∧ firstLoop.range.cmp.Other j := by decide
  exact ⟨anchors_preserved (fun j hj => h j (H j hj).1 (H j hj).2) hA,(h 20 (by decide) (by decide)).symm ▸ h20⟩

private theorem inner_poll (M : LogGraph.Machine q a) (bits : List Bool) (p : Bool) (k w i : ℕ)
    (hw : 0 < w) (hk : k ≤ w) (cap : MainBounds M bits.length w) (hi : i < vertexCount M bits.length) :
    secondLoop.Polled p k (vertexCount M bits.length+3) (vertexCount M bits.length) (Inner M bits.length p k i)
      (edgeEvent M bits i) (edgeStep M p) (.start bits) w := by
  intro v hv ⟨⟨hB,hF⟩,h17,h19⟩ _ hlt h20 hc
  change v 18 < vertexCount M bits.length at hlt
  change v 20 < 2 at h20
  change v 50+sendCount p (edgeEvent M bits i (v 18)) < 2^w at hc
  rw [← h17] at hc
  obtain ⟨z,hz,hzB,hzF,hz17,hz18,hz19,hz20,hz50,hzE⟩ := edge_step_changes M bits p k w hw hk cap
    v hv hB hF (by rwa [h17]) hlt hc
  rw [h17] at hz50 hzE
  exact ⟨z,hz,⟨⟨hzB,hzF⟩,hz17.trans h17,hz19.symm ▸ h19⟩,hzB.1.2.1,hz18,hz20.symm ▸ h20,hz50,hzE⟩

theorem sweep_second_changes (M : LogGraph.Machine q a) (bits : List Bool) (p : Bool) (k w : ℕ)
    (hw : 0 < w) (hk : k ≤ w) (cap : MainBounds M bits.length w)
    (v : Values 96) (hv : Fits v w) (hI : EdgeReady M bits.length p k v)
    (hi : v 17 < vertexCount M bits.length) (h19 : v 19 < 2) (h20 : v 20 < 2)
    (hC : v 50+sendCount p (secondSweep M bits (v 17)) < 2^w) :
    ∃ z, Fits z w ∧ EdgeReady M bits.length p k z ∧ z 17 = v 17 ∧ z 19 < 2 ∧ z 20 = 0 ∧
      z 50 = v 50+sendCount p (secondSweep M bits (v 17)) ∧
      Changes (sweepSecond M p) (.start bits) w v
        (sendRows p k (vertexCount M bits.length+3) (secondSweep M bits (v 17))) z := by
  let src := Grid.Closed.Tape.start bits
  let a := Function.update v 18 0
  have ha := updates_fit hv 18 0 (Nat.two_pow_pos w)
  have he : ∀ j ∈ anchorSlots, a j = v j := by
    intro j h
    have H : ∀ j : Slot, j ∈ anchorSlots → j ≠ 18 := by decide
    simp [a,H _ h]
  have haI : Inner M bits.length p k (v 17) a :=
    ⟨anchors_preserved he hI,by simp [a],by simpa [a] using h19⟩
  have hC' : a 50+sendCount p (secondSweep M bits (v 17)) < 2^w := by simpa [a] using hC
  obtain ⟨z,hz,hzI,_,_,hz20,hz50,hzE⟩ := secondLoop.program_changes p k (vertexCount M bits.length+3)
    (vertexCount M bits.length) _ (inner_stable M bits.length p k (v 17)) _ _ src w hw
    (inner_poll M bits p k w (v 17) hw hk cap hi) a ha haI (by simp [a,secondLoop])
    haI.1.1.1.2.1 (by simpa [a,secondLoop,secondCompare] using h20) hC'
  exact ⟨z,hz,hzI.1,hzI.2.1,hzI.2.2,hz20,by simpa [a,secondLoop] using hz50,
    (erase_changes src w v 18).seq hzE⟩

private theorem outer_poll (M : LogGraph.Machine q a) (bits : List Bool) (p : Bool) (k w : ℕ)
    (hw : 0 < w) (hk : k ≤ w) (cap : MainBounds M bits.length w) :
    firstLoop.Polled p k (vertexCount M bits.length+3) (vertexCount M bits.length) (Outer M bits.length p k)
      (secondSweep M bits) (sweepSecond M p) (.start bits) w := by
  intro v hv ⟨hI,h20⟩ _ h17 h19 hC
  obtain ⟨z,hz,hzI,hz17,hz19,hz20,hz50,hzE⟩ := sweep_second_changes M bits p k w hw hk cap v hv hI h17 h19 h20 hC
  exact ⟨z,hz,⟨hzI,by simp [hz20]⟩,hzI.1.1.2.1,hz17,hz19,hz50,hzE⟩

theorem sweep_first_changes (M : LogGraph.Machine q a) (bits : List Bool) (p : Bool) (k w : ℕ)
    (hw : 0 < w) (hk : k ≤ w) (cap : MainBounds M bits.length w)
    (v : Values 96) (hv : Fits v w) (hI : EdgeReady M bits.length p k v) (h19 : v 19 < 2) (h20 : v 20 < 2)
    (hC : v 50+sendCount p (firstSweep M bits) < 2^w) :
    ∃ z, Fits z w ∧ EdgeReady M bits.length p k z ∧ z 19 = 0 ∧ z 20 < 2 ∧
      z 50 = v 50+sendCount p (firstSweep M bits) ∧
      Changes (sweepFirst M p) (.start bits) w v (sendRows p k (vertexCount M bits.length+3) (firstSweep M bits)) z := by
  let src := Grid.Closed.Tape.start bits
  let a := Function.update v 17 0
  have ha := updates_fit hv 17 0 (Nat.two_pow_pos w)
  have he : ∀ j ∈ anchorSlots, a j = v j := by
    intro j h
    have H : ∀ j : Slot, j ∈ anchorSlots → j ≠ 17 := by decide
    simp [a,H _ h]
  have haI : Outer M bits.length p k a := ⟨anchors_preserved he hI,by simpa [a] using h20⟩
  have hC' : a 50+sendCount p (firstSweep M bits) < 2^w := by simpa [a] using hC
  obtain ⟨z,hz,hzI,_,_,hz19,hz50,hzE⟩ := firstLoop.program_changes p k (vertexCount M bits.length+3)
    (vertexCount M bits.length) _ (outer_stable M bits.length p k) _ _ src w hw
    (outer_poll M bits p k w hw hk cap) a ha haI (by simp [a,firstLoop])
    haI.1.1.1.2.1 (by simpa [a,firstLoop,firstCompare] using h19) hC'
  exact ⟨z,hz,hzI.1,hz19,hzI.2,by simpa [a,firstLoop] using hz50,
    (erase_changes src w v 17).seq hzE⟩

end Grid.Closed.Graph
