import Grid.ClosedDecodeLabel
import Grid.ClosedGraphInput
import Grid.ClosedGraphSink

/-! The non-sink branch reads the original binary input, extracts the
current work digit, then evaluates the fixed finite transition list. -/
namespace Grid.Closed.Graph
open Register Code Macro LogGraph

def PairCapacity (M : LogGraph.Machine q a) (n w : ℕ) : Prop :=
  q ≤ 2^w ∧ a ≤ 2^w ∧ 4 ≤ 2^w ∧ n+2 < 2^w ∧ workSize M n < 2^w ∧ a^workSize M n < 2^w

def PairRegisters (M : LogGraph.Machine q a) (n : ℕ) (v : Values 96) : Prop :=
  Radices M n v ∧ v 2 = n+1

def pairTouched : List Slot :=
  [34,40,45,89,93,94] ++ digitClobbered 35 ++ transitionTouched

def localPair (M : LogGraph.Machine q a) : Program :=
  readInput 34 27 ≫ₛ digit 35 29 28 ≫ₛ commands ((transitions M).map testChoice)

theorem local_pair_changes (M : LogGraph.Machine q a) (bits : List Bool) (w : ℕ)
    (v : Values 96) (hv : Fits v w) (hw : 0 < w) (cap : PairCapacity M bits.length w)
    (layout : PairRegisters M bits.length v) (flags : TransitionFlags v) (hV : v 21 = 0)
    (r t : Raw M bits.length) (hA : RegistersFor v (fieldBank false) r) (hB : RegistersFor v (fieldBank true) t) :
    ∃ z, Fits z w ∧ TransitionFlags z ∧ z 21 = (rawLocalCheck M bits.get r t).toNat ∧
      (∀ j, j ∉ pairTouched → z j = v j) ∧ Changes (localPair M) (.start bits) w v [] z := by
  obtain ⟨hq,ha,h4,hi,hj,hp⟩ := cap
  obtain ⟨⟨h5,h6,_,_,_⟩,h2⟩ := layout
  obtain ⟨_,h23,h40,h41,h92⟩ := flags
  obtain ⟨h26,h27,h28,h29⟩ := hA
  obtain ⟨h30,h31,h32,h33⟩ := hB
  let src := Grid.Closed.Tape.start bits
  obtain ⟨u,hu,hu34,hu40,huK,huE⟩ := input_changes bits w v hv (by omega) r.2.1 h27 h2 h40
  have hUK (j : Slot) (h : j ∉ ([34,40,45,89,93,94] : List Slot)) : u j = v j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    exact huK j h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  have hp' : u 5^(u 6-1-u 28) < 2^w := by
    rw [hUK 5 (by decide),hUK 6 (by decide),h5,h6]
    exact (Nat.pow_le_pow_right (Nat.zero_le _ |>.trans_lt M.blank.isLt)
      ((Nat.sub_le ..).trans (Nat.sub_le ..))).trans_lt hp
  have hdg := digit_changes src w u hu hw 0 ((hUK 92 (by decide)).symm ▸ h92)
  have he : ∃ f : Values 96, Fits f w ∧ f 92 < 2 ∧ f 35 = (u 29/u 5^(u 6-1-u 28))%u 5 ∧
      (∀ j, j ∉ digitClobbered 35 → f j = u j) ∧ Changes (digit 35 29 28) src w u [] f := hdg hp'
  obtain ⟨f,hf,hf92,hf35,hfK,hfE⟩ := he
  have hKeep (j : Slot) (h : j ∉ digitClobbered 35) (k : j ∉ ([34,40,45,89,93,94] : List Slot)) : f j = v j :=
    (hfK j h).trans (hUK j k)
  have hFA : RegistersFor f (fieldBank false) r :=
    ⟨(hKeep 26 (by decide) (by decide)).trans h26,(hKeep 27 (by decide) (by decide)).trans h27,
      (hKeep 28 (by decide) (by decide)).trans h28,(hKeep 29 (by decide) (by decide)).trans h29⟩
  have hFB : RegistersFor f (fieldBank true) t :=
    ⟨(hKeep 30 (by decide) (by decide)).trans h30,(hKeep 31 (by decide) (by decide)).trans h31,
      (hKeep 32 (by decide) (by decide)).trans h32,(hKeep 33 (by decide) (by decide)).trans h33⟩
  have hf21 : f 21 = 0 := (hKeep 21 (by decide) (by decide)).trans hV
  have f5 := (hKeep 5 (by decide) (by decide)).trans h5
  have f6 := (hKeep 6 (by decide) (by decide)).trans h6
  have hF : TransitionFlags f := ⟨by simp [hf21],(hKeep 23 (by decide) (by decide)).symm ▸ h23,
    (hfK 40 (by decide)).symm ▸ hu40,(hKeep 41 (by decide) (by decide)).symm ▸ h41,hf92⟩
  have hFC : TransitionCapacity f w q a := by
    have rI : f 27 < bits.length+2 := hFA.2.1.symm ▸ r.2.1.isLt
    have rJ : f 28 < workSize M bits.length := hFA.2.2.1.symm ▸ r.2.2.1.isLt
    have tI : f 31 < bits.length+2 := hFB.2.1.symm ▸ t.2.1.isLt
    have tJ : f 32 < workSize M bits.length := hFB.2.2.1.symm ▸ t.2.2.1.isLt
    exact ⟨hq,ha,h4,by omega,by omega,by omega,by omega,f5.symm ▸ (Nat.zero_le _ |>.trans_lt M.blank.isLt),
      by simpa [f5,f6] using hp⟩
  obtain ⟨z,hz,hzF,hz21,hzK,hzE⟩ := choices_changes src w hw (transitions M) f hf hFC hF false hf21
  have h34 : f 34 = symbolNumber (inputSymbol bits.get r.2.1) := (hfK 34 (by decide)).trans hu34
  have h35 : f 35 = (readDigit a (workSize M bits.length) r.2.2.2 r.2.2.1).val := by
    rw [hf35,hUK 29 (by decide),hUK 28 (by decide),hUK 5 (by decide),hUK 6 (by decide),
      h5,h6,numeric_digit a (Nat.zero_le _ |>.trans_lt M.blank.isLt)]
    simpa [fieldBank] using congrArg₂ (fun d j : ℕ => d / a^(workSize M bits.length-1-j)%a) h29 h28
  refine ⟨z,hz,hzF,?_,?_,huE.seq (hfE.seq hzE)⟩
  · simpa only [Bool.false_or,choices_meaning M bits.get f r t f5 f6 hFA hFB h34 h35] using hz21
  · intro j hj
    have h₀ : j ∉ ([34,40,45,89,93,94] : List Slot) := fun h => hj (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h))))
    have h₁ : j ∉ digitClobbered 35 := fun h => hj (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h))))
    have h₂ : j ∉ transitionTouched := fun h => hj (List.mem_append.mpr (Or.inr h))
    exact (hzK j h₂).trans (hKeep j h₁ h₀)

end Grid.Closed.Graph
