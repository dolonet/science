import Grid.ClosedGraphAny
import Grid.ClosedDigitMeaning

/-! The transition flags refer to the same input symbol, tape digits,
and successor relation as the labelled configuration graph. -/
namespace Grid.Closed.Graph
open Register LogGraph

def RegistersFor (v : Values 96) (f : Fields) (r : Raw M n) : Prop :=
  v f.state = r.1.val ∧ v f.input = r.2.1.val ∧ v f.head = r.2.2.1.val ∧ v f.tape = r.2.2.2.val

def validFields (v : Values 96) (s : Fin q) (b : InputSymbol) (c : Fin a) (ins : LogGraph.Instruction q a) : Prop :=
  v 26 = s.val ∧ v 34 = symbolNumber b ∧ v 35 = c.val ∧ v 30 = ins.state.val ∧
  moved ins.inputMove (v 27) (v 31) ∧ moved ins.workMove (v 28) (v 32)

theorem transition_iff (v : Values 96) (s : Fin q) (b : InputSymbol) (c : Fin a) (ins : LogGraph.Instruction q a) :
    validTransition v s b c ins ↔ validFields v s b c ins ∧ allCells v ins.write.val (v 6) := by
  simp [validTransition,validFields,transitionTests,List.all,Bool.and_eq_true]

theorem symbolNumber_injective : Function.Injective symbolNumber := by
  intro b c h
  cases b <;> cases c <;> first | rfl | contradiction

theorem decoded_cells (M : LogGraph.Machine q a) (n : ℕ) (v : Values 96)
    (r t : Raw M n) (h5 : v 5 = a) (h6 : v 6 = workSize M n)
    (hR : RegistersFor v (fieldBank false) r) (hT : RegistersFor v (fieldBank true) t)
    (z : Fin a) :
    allCells v z.val (v 6) ↔ (∀ i : Fin (workSize M n),
      readDigit a (workSize M n) t.2.2.2 i = if i = r.2.2.1 then z else readDigit a _ r.2.2.2 i) := by
  obtain ⟨_,_,h28,h29⟩ := hR
  obtain ⟨_,_,_,h33⟩ := hT
  change v 28 = r.2.2.1.val at h28
  change v 29 = r.2.2.2.val at h29
  change v 33 = t.2.2.2.val at h33
  have ha : 0 < a := z.isLt |> (Nat.zero_le _).trans_lt
  calc
    allCells v z.val (v 6) ↔ allCells v z.val (workSize M n) := by rw [h6]
    _ ↔ _ := by
      unfold allCells sameCell
      apply forall_congr'
      intro i
      simp only [h5,h6,h28,h29,h33]
      by_cases h : i = r.2.2.1
      · simp [h,numeric_digit a ha,Fin.ext_iff]
      · have hv : i.val ≠ r.2.2.1.val := fun e => h (Fin.ext e)
        simp only [h,hv,if_false,numeric_digit a ha,Fin.ext_iff]

theorem choices_meaning (M : LogGraph.Machine q a) (x : Fin n → Bool) (v : Values 96)
    (r t : Raw M n) (h5 : v 5 = a) (h6 : v 6 = workSize M n)
    (hR : RegistersFor v (fieldBank false) r) (hT : RegistersFor v (fieldBank true) t)
    (h34 : v 34 = symbolNumber (inputSymbol x r.2.1))
    (h35 : v 35 = (readDigit a (workSize M n) r.2.2.2 r.2.2.1).val) :
    (transitions M).any (viable v) = rawLocalCheck M x r t := by
  have hCells := decoded_cells M n v r t h5 h6 hR hT
  obtain ⟨h26,h27,h28,_⟩ := hR
  obtain ⟨h30,h31,h32,_⟩ := hT
  change v 26 = r.1.val at h26
  change v 27 = r.2.1.val at h27
  change v 28 = r.2.2.1.val at h28
  change v 30 = t.1.val at h30
  change v 31 = t.2.1.val at h31
  change v 32 = t.2.2.1.val at h32
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,rawLocalCheck_true]
  constructor
  · rintro ⟨⟨s,b,c,ins⟩,ht,hv⟩
    have hc : validTransition v s b c ins := by simpa [viable] using hv
    obtain ⟨hc,hl⟩ := (transition_iff ..).mp hc
    obtain ⟨hs,hb,hd,hs',hi,hj⟩ := hc
    rw [h26] at hs
    rw [h34] at hb
    rw [h35] at hd
    have heS : r.1 = s := Fin.ext hs
    subst s
    have he := symbolNumber_injective hb
    subst b
    have hc' := Fin.ext hd
    subst c
    exact ⟨ins,(ordered_transition M ..).mp ht,Fin.ext (h30.symm.trans hs'),
      (moved_iff ..).mp (by rwa [h27,h31] at hi),(moved_iff ..).mp (by rwa [h28,h32] at hj),
      (hCells _).mp hl⟩
  · intro h
    obtain ⟨ins,hi,hs,hm,hw,hcells⟩ := h
    refine ⟨(r.1,inputSymbol x r.2.1,readDigit a _ r.2.2.2 r.2.2.1,ins),(ordered_transition M ..).mpr hi,?_⟩
    simp only [viable,decide_eq_true_eq,transition_iff]
    exact ⟨⟨h26,h34,h35,h30.trans (congrArg Fin.val hs),
      by rw [h27,h31]; exact (moved_iff ..).mpr hm,by rw [h28,h32]; exact (moved_iff ..).mpr hw⟩,
      (hCells _).mpr hcells⟩

end Grid.Closed.Graph
