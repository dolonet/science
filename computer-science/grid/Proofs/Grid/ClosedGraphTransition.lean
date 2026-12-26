import Grid.ClosedRequire

/-! A full transition test on two unpacked configurations. The stated
slots are the original input fields read by the static checker. -/
namespace Grid.Closed.Graph
open Register Code Macro LogGraph

def transitionTests (v : Values 96) (s : Fin q) (b : InputSymbol) (c : Fin a) (ins : LogGraph.Instruction q a) : Tests :=
  [(testConst 40 26 s.val,decide (v 26 = s.val)),
   (testConst 40 34 (symbolNumber b),decide (v 34 = symbolNumber b)),
   (testConst 40 35 c.val,decide (v 35 = c.val)),
   (testConst 40 30 ins.state.val,decide (v 30 = ins.state.val)),
   (moveOK 40 27 31 ins.inputMove,decide (moved ins.inputMove (v 27) (v 31))),
   (moveOK 40 28 32 ins.workMove,decide (moved ins.workMove (v 28) (v 32)))]

def validTransition (v : Values 96) (s : Fin q) (b : InputSymbol) (c : Fin a) (ins : LogGraph.Instruction q a) : Prop :=
  (transitionTests v s b c ins).all Prod.snd = true ∧ allCells v ins.write.val (v 6)

instance (v : Values 96) (s : Fin q) (b : InputSymbol) (c : Fin a) (ins : LogGraph.Instruction q a) :
    Decidable (validTransition v s b c ins) := by unfold validTransition; infer_instance

def transitionTouched : List Slot := 21::(testRegisters ++ scanTouched)

def TransitionFlags (v : Values 96) : Prop :=
  v 21 < 2 ∧ v 23 < 2 ∧ v 40 < 2 ∧ v 41 < 2 ∧ v 92 < 2

def TransitionCapacity (v : Values 96) (w : ℕ) (q a : ℕ) : Prop :=
  q ≤ 2^w ∧ a ≤ 2^w ∧ 4 ≤ 2^w ∧
  v 27 + 1 < 2^w ∧ v 28 + 1 < 2^w ∧ v 31 + 1 < 2^w ∧ v 32 + 1 < 2^w ∧
  0 < v 5 ∧ v 5^v 6 < 2^w

private def During (old : Values 96) (w : ℕ) (v : Values 96) : Prop :=
  Fits v w ∧ TransitionFlags v ∧ (∀ j, j ∉ testRegisters → v j = old j)

private def After (v : Values 96) (w : ℕ) (letter : ℕ) (ok : Bool) (u : Values 96) : Prop :=
  Fits u w ∧ TransitionFlags u ∧
  u 21 = (if ok = true ∧ allCells v letter (v 6) then 1 else v 21) ∧
  ∀ j, j ∉ transitionTouched → u j = v j

private theorem quiet_trans (v u : Values 96) (w : ℕ) (bits : Bool) (old : Values 96)
    (h : During old w v) (t : TestResult v u w bits) : During old w u := by
  obtain ⟨_,⟨h21,h23,_,h41,h92⟩,hK⟩ := h
  obtain ⟨hu,hu40,huK⟩ := t
  exact ⟨hu,⟨(huK 21 (by decide)) ▸ h21,(huK 23 (by decide)) ▸ h23,
    hu40.symm ▸ flag_lt_two bits,(huK 41 (by decide)) ▸ h41,(huK 92 (by decide)) ▸ h92⟩,
    fun j hj => (huK j hj).trans (hK j hj)⟩

private theorem notTest {j : Slot} (hj : j ∉ transitionTouched) : j ∉ testRegisters := fun h =>
  hj (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl h)))

private theorem notScan {j : Slot} (hj : j ∉ transitionTouched) : j ∉ scanTouched := fun h =>
  hj (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr h)))

private theorem notAnswer {j : Slot} (hj : j ∉ transitionTouched) : j ≠ 21 := fun h =>
  hj (h.symm ▸ List.mem_cons_self ..)

private theorem tests_ok (input : Grid.Closed.Tape) (old : Values 96) (w : ℕ) (hw : 0 < w)
    (cap : TransitionCapacity old w q a) (s : Fin q) (b : InputSymbol) (c : Fin a) (ins : LogGraph.Instruction q a) :
    ∀ x ∈ transitionTests old s b c ins, ∀ v, During old w v →
      ∃ u, TestResult v u w x.2 ∧ Changes x.1 input w v [] u := by
  intro x hx v ⟨hv,⟨_,_,h40,_,_⟩,hK⟩
  obtain ⟨cq,ca,cb,ci,cj,ci',cj',_,_⟩ := cap
  have hc : symbolNumber b < 2^w := (show symbolNumber b < 4 by cases b <;> decide).trans_le cb
  have hm (i j : Slot) (hi : i ∉ testRegisters) (hj : j ∉ testRegisters)
      (hI : old i+1 < 2^w) (hJ : old j+1 < 2^w) (d : Move) :=
    move_changes input w v hv hw h40 i j hi hj (by rwa [hK i hi]) (by rwa [hK j hj]) d
  simp only [transitionTests,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with hx | hx | hx | hx | hx | hx <;> subst x
  · simpa only [hK 26 (by decide)] using test_const_changes input w v hv hw h40 26 (by decide) _ (s.isLt.trans_le cq)
  · simpa only [hK 34 (by decide)] using test_const_changes input w v hv hw h40 34 (by decide) _ hc
  · simpa only [hK 35 (by decide)] using test_const_changes input w v hv hw h40 35 (by decide) _ (c.isLt.trans_le ca)
  · simpa only [hK 30 (by decide)] using test_const_changes input w v hv hw h40 30 (by decide) _ (ins.state.isLt.trans_le cq)
  · simpa only [hK 27 (by decide),hK 31 (by decide)] using hm 27 31 (by decide) (by decide) ci ci' ins.inputMove
  · simpa only [hK 28 (by decide),hK 32 (by decide)] using hm 28 32 (by decide) (by decide) cj cj' ins.workMove

private theorem finish_test (input : Grid.Closed.Tape) (old : Values 96) (w : ℕ) (hw : 0 < w)
    (write : ℕ) (hwrite : write < 2^w) (hb : 0 < old 5) (hp : old 5^old 6 < 2^w) :
    ∀ v, During old w v → ∃ u, After old w write true u ∧
      Changes (letterCheck write ≫ₛ ifPred 41 (setPred 21 true) .skip) input w v [] u := by
  intro v ⟨hv,⟨h21,h23,h40,h41,h92⟩,hK⟩
  obtain ⟨z,hz,hz40,hz92,hz23,_,hz41,hzK,hzE⟩ := letterCheck_changes input w v hv hw write hwrite
    (by rwa [hK 5 (by decide)]) (by rwa [hK 5 (by decide),hK 6 (by decide)]) h23 h40 h41 h92
  have hCells : allCells v write (v 6) ↔ allCells old write (old 6) := by
    calc
      allCells v write (v 6) ↔ allCells old write (v 6) := by
        simp only [allCells,sameCell,hK 5 (by decide),hK 6 (by decide),hK 28 (by decide),
          hK 29 (by decide),hK 33 (by decide)]
      _ ↔ allCells old write (old 6) := by rw [hK 6 (by decide)]
  have hz21 : z 21 = old 21 := (hzK 21 (by decide)).trans (hK 21 (by decide))
  have hz21lt : z 21 < 2 := (hzK 21 (by decide)).symm ▸ h21
  have hSaved (j : Slot) (hj : j ∉ transitionTouched) : z j = old j :=
    (hzK j (notScan hj)).trans (hK j (notTest hj))
  by_cases h : allCells old write (old 6)
  · let t := Function.update z 21 1
    have ht := updates_fit hz 21 1 (below_pow w hw)
    have hF : z 41 = true.toNat := by simpa [hCells.mpr h] using hz41
    have htE := setPred_changes input w z 21 true hw hz hz21lt
    refine ⟨t,⟨ht,⟨by simp [t],?_,?_,?_,?_⟩,?_,?_⟩,hzE.seq ?_⟩
    · simp [t,hz23]
    · simpa [t] using hz40
    · simp [t,hF]
    · simpa [t] using hz92
    · simp [t,h]
    · intro j hj
      simpa [t,notAnswer hj] using hSaved j hj
    · exact branch_flag input w z hw 41 true hF _ _ htE
  · have hh : ¬ allCells v write (v 6) := fun hc => h (hCells.mp hc)
    have hF : z 41 = false.toNat := by simpa [hh] using hz41
    exact ⟨z,⟨hz,⟨hz21lt,by simp [hz23],hz40,by simp [hF],hz92⟩,by simpa [h] using hz21,hSaved⟩,
      hzE.seq (branch_flag input w z hw 41 false hF _ _ (.skip _))⟩

private theorem reject_test (old : Values 96) (w write : ℕ) :
    ∀ v, During old w v → After old w write false v := by
  rintro v ⟨hv,hFlags,hK⟩
  exact ⟨hv,hFlags,by simpa using hK 21 (by decide),fun j hj => hK j (notTest hj)⟩

theorem transition_changes (input : Grid.Closed.Tape) (w : ℕ) (v : Values 96) (hv : Fits v w) (hw : 0 < w)
    (cap : TransitionCapacity v w q a) (flags : TransitionFlags v)
    (s : Fin q) (b : InputSymbol) (c : Fin a) (ins : LogGraph.Instruction q a) :
    ∃ u, Fits u w ∧ TransitionFlags u ∧ u 21 = (if validTransition v s b c ins then 1 else v 21) ∧
      (∀ j, j ∉ transitionTouched → u j = v j) ∧ Changes (transitionCheck s b c ins) input w v [] u := by
  have hwrite := ins.write.isLt.trans_le cap.2.1
  obtain ⟨u,hu,huE⟩ := required_changes input w hw
    (During v w) (After v w ins.write.val) _ (transitionTests v s b c ins)
    (fun x y b => quiet_trans x y w b v) (tests_ok input v w hw cap s b c ins)
    (finish_test input v w hw ins.write.val hwrite cap.2.2.2.2.2.2.2.1 cap.2.2.2.2.2.2.2.2)
    (reject_test v w _) v ⟨hv,flags,fun _ _ => rfl⟩
  exact ⟨u,hu.1,hu.2.1,hu.2.2.1,hu.2.2.2,huE⟩

end Grid.Closed.Graph
