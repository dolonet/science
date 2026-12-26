import Grid.RSpaceChoiceTrace

/-! Replay a supplied witness through the finite controller. The
controller enters its absorbing EOF state precisely when a request
observes the end. There is no stored witness on its work tracks. -/
namespace Grid.Register.RSpace.Choice
open Closed

@[simp] theorem Script.entry_det (p : Code r) (f z : ℕ) :
    (.deterministic p : Script r).entry f z = p.entry f z := rfl

@[simp] theorem Script.entry_request (p q a : Script r) (f z : ℕ) :
    (.request p q a : Script r).entry f z = f := by simp [entry,length]

@[simp] theorem Script.entry_branch (b : Closed.Test r) (p q : Script r) (f z : ℕ) :
    (.branch b p q : Script r).entry f z = f := by simp [entry,length]

@[simp] theorem Script.entry_repeat (b : Closed.Test r) (p : Script r) (f z : ℕ) :
    (.repeatWhile b p : Script r).entry f z = f := by simp [entry,length]

theorem Script.entry_seq (p q : Script r) (f z : ℕ) :
    (.seq p q : Script r).entry f z = p.entry f (q.entry (f+p.length) z) := by
  by_cases hp : p.length=0 <;> by_cases hq : q.length=0 <;> simp [entry,length,hp,hq]

private theorem boundary {p : Script r} {f z m : ℕ} (hf : f ≤ m) (hz : z < m+2) :
    p.entry f z < m+2 := by unfold Script.entry; split <;> omega

theorem replay {p : Script r} {s t : Store r} {x y : List Bool} (h : Eval p s x t y)
    (m : Table r) (a : Fin (m.length+2)) (b : Bool) (hb : b = true → x = []) (f z : ℕ)
    (seg : Segment m (p.assemble f z) f) (hf : f+p.length ≤ m.length) (hz : z < m.length+2) :
    ∃ c : Bool, (c = true → y = []) ∧
      Steps m a (location m (p.entry f z) b s) (location m z c t) := by
  induction h generalizing b f z with
  | det H => exact ⟨b,hb,deterministic_trace H m a b f z seg hf hz⟩
  | @zero p q a₀ s t x y _ ih =>
    have he : b = false := Bool.eq_false_iff.mpr (fun z => List.noConfusion (hb z))
    subst b
    simp only [Script.entry_request]
    simp only [Script.assemble] at seg
    simp only [Script.length] at hf
    have hz' : p.entry (f+1) z < m.length+2 := boundary (by omega) hz
    have hf' : f < m.length+2 := by omega
    obtain ⟨c,hc,H⟩ := ih false (by simp) (f+1) z seg.tail.left.left (by omega) hz
    refine ⟨c,hc,Relation.ReflTransGen.head ?_ H⟩
    rw [location_in hf',location_in hz']
    exact requestBit m a s ⟨f,hf'⟩ _ _ _ seg.at_zero false hz'
  | @one p q a₀ s t x y _ ih =>
    have he : b = false := Bool.eq_false_iff.mpr (fun z => List.noConfusion (hb z))
    subst b
    simp only [Script.entry_request]
    simp only [Script.assemble] at seg
    simp only [Script.length] at hf
    have hz' : q.entry (f+1+p.length) z < m.length+2 := boundary (by omega) hz
    have hf' : f < m.length+2 := by omega
    have hs := seg.tail.left.right
    simp only [Script.assemble_length] at hs
    obtain ⟨c,hc,H⟩ := ih false (by simp) _ z hs (by omega) hz
    refine ⟨c,hc,Relation.ReflTransGen.head ?_ H⟩
    rw [location_in hf',location_in hz']
    exact requestBit m a s ⟨f,hf'⟩ _ _ _ seg.at_zero true hz'
  | @eof p q a₀ s t y _ ih =>
    simp only [Script.entry_request]
    simp only [Script.assemble] at seg
    simp only [Script.length] at hf
    have hz' : a₀.entry (f+1+p.length+q.length) z < m.length+2 := boundary (by omega) hz
    have hf' : f < m.length+2 := by omega
    have hs := seg.tail.right
    simp only [List.length_append,Script.assemble_length] at hs
    rw [← Nat.add_assoc] at hs
    obtain ⟨c,hc,H⟩ := ih true (by simp) _ z hs (by omega) hz
    refine ⟨c,hc,Relation.ReflTransGen.head ?_ H⟩
    rw [location_in hf',location_in hz']
    exact requestEnd m a s ⟨f,hf'⟩ _ _ _ seg.at_zero b hz'
  | @seq p q s t u x y rest _ _ ip iq =>
    rw [Script.entry_seq]
    simp only [Script.assemble] at seg
    simp only [Script.length] at hf
    have hq : q.entry (f+p.length) z < m.length+2 := boundary (by omega) hz
    have hr := seg.right
    simp only [Script.assemble_length] at hr
    obtain ⟨c,hc,H⟩ := ip b hb f (q.entry (f+p.length) z) seg.left (by omega) hq
    obtain ⟨d,hd,G⟩ := iq c hc (f+p.length) z hr (by omega) hz
    exact ⟨d,hd,H.trans G⟩
  | @yes e p q s t x y he _ ih =>
    rw [Script.entry_branch]
    simp only [Script.assemble] at seg
    simp only [Script.length] at hf
    have hq : p.entry (f+1) z < m.length+2 := boundary (by omega) hz
    have first := step_local m a s f (p.entry (f+1) z) b (by omega) hq
      (.jumpIf e (p.entry (f+1) z) (q.entry (f+1+p.length) z)) seg.at_zero (by simp [Closed.Instruction.next,he])
    obtain ⟨c,hc,H⟩ := ih b hb _ z seg.tail.left (by omega) hz
    exact ⟨c,hc,Relation.ReflTransGen.head first H⟩
  | @no e p q s t x y he _ ih =>
    rw [Script.entry_branch]
    simp only [Script.assemble] at seg
    simp only [Script.length] at hf
    have hq : q.entry (f+1+p.length) z < m.length+2 := boundary (by omega) hz
    have first := step_local m a s f (q.entry (f+1+p.length) z) b (by omega) hq
      (.jumpIf e (p.entry (f+1) z) (q.entry (f+1+p.length) z)) seg.at_zero (by simp [Closed.Instruction.next,he])
    have hs := seg.tail.right
    simp only [Script.assemble_length] at hs
    obtain ⟨c,hc,H⟩ := ih b hb _ z hs (by omega) hz
    exact ⟨c,hc,Relation.ReflTransGen.head first H⟩
  | @stop e p s x he =>
    rw [Script.entry_repeat]
    simp only [Script.assemble] at seg
    simp only [Script.length] at hf
    exact ⟨b,hb,Relation.ReflTransGen.single (step_local m a s f z b (by omega) hz
      (.jumpIf e (p.entry (f+1) f) z) seg.at_zero (by simp [Closed.Instruction.next,he]))⟩
  | @again e p s t u x y rest he _ _ ip iq =>
    rw [Script.entry_repeat]
    have hs := seg
    simp only [Script.assemble] at hs
    have hF : f < m.length+2 := by simp only [Script.length] at hf; omega
    have hB : f+1+p.length ≤ m.length := by simp only [Script.length] at hf; omega
    have hq : p.entry (f+1) f < m.length+2 := boundary (by omega) hF
    have first := step_local m a s f (p.entry (f+1) f) b hF hq
      (.jumpIf e (p.entry (f+1) f) z) hs.at_zero (by simp [Closed.Instruction.next,he])
    obtain ⟨c,hc,H⟩ := ip b hb _ f hs.tail hB hF
    obtain ⟨d,hd,G⟩ := iq c hc f z seg hf hz
    exact ⟨d,hd,Relation.ReflTransGen.head first (H.trans (by simpa only [Script.entry_repeat] using G))⟩

end Grid.Register.RSpace.Choice
