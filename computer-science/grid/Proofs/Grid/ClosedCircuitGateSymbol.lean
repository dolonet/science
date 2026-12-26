import Grid.ClosedCircuitGateRefs

/-! Read back the fixed local transition table. The writer inspects the
single current triple index and evaluates no earlier circuit gate. -/
namespace Grid.Closed.Circuit
open Register Code Macro TimeCircuit Complexity.CookTableau
open Graph (Slot)
variable {q a r : ℕ} {M : Complexity.CookTableau.Machine q a r}

abbrev symbolCount (q a : ℕ) := alphabetSize q a
abbrev Triple (q a : ℕ) := Fin (triples (symbolCount q a))

def nextSymbol (D : Deterministic M) (i : Triple q a) : Fin (symbolCount q a) :=
  let (l,c,r) := (tripleIndex (symbolCount q a)).symm i
  let cell := cellIndex q a
  cell (D.localUpdate (cell.symm l) (cell.symm c) (cell.symm r))

def lookSymbol (D : Deterministic M) (i : Triple q a) : Graph.Program :=
  Graph.testConst 40 29 i.val ≫ₛ ifPred 40 (install 37 (nextSymbol D i).val) .skip

def symbolTouched : List Slot := 37::Graph.testRegisters

theorem lookup_symbol (D : Deterministic M) (x : List Bool) (w : ℕ) (hw : 0 < w)
    (v : Values 96) (hv : Fits v w) (hf : v 40 < 2) (i : Triple q a)
    (hT : triples (symbolCount q a) < 2^w) (hS : symbolCount q a < 2^w) :
    ∃ z, Fits z w ∧ z 40 < 2 ∧ z 37 = (if v 29 = i.val then (nextSymbol D i).val else v 37) ∧
      Except v z symbolTouched ∧ Changes (lookSymbol D i) (.start x) w v [] z := by
  obtain ⟨t,⟨ht,htF,htK⟩,htE⟩ := Graph.test_const_changes (.start x) w v hv hw hf 29 (by decide) i.val
    (i.isLt.trans hT)
  have tF : t 40 < 2 := htF.symm ▸ flag_lt_two _
  by_cases h : v 29 = i.val
  · let z := Function.update t 37 (nextSymbol D i).val
    have hl := (nextSymbol D i).isLt.trans hS
    have he := branch_flag (.start x) w t hw 40 (decide (v 29 = i.val)) htF
      (install 37 (nextSymbol D i).val) .skip (by simpa [h,z] using install_changes (.start x) w t 37 _ hl)
    refine ⟨z,updates_fit ht _ _ hl,by simpa [z] using tF,by simp [z,h],?_,htE.seq he⟩
    intro j hj
    simp only [symbolTouched,List.mem_cons,not_or] at hj
    simpa [z,hj.1] using htK j hj.2
  · have he := branch_flag (.start x) w t hw 40 (decide (v 29 = i.val)) htF
      (install 37 (nextSymbol D i).val) .skip (show Changes (if decide (v 29 = i.val) then
          install 37 (nextSymbol D i).val else .skip) (.start x) w t [] t from by simp [h]; exact .skip _)
    exact ⟨t,ht,tF,by simpa [h] using htK 37 (by decide),fun j hj => htK j
      (fun h => hj (List.mem_cons_of_mem _ h)),htE.seq he⟩

theorem scan_symbols (D : Deterministic M) (x : List Bool) (w : ℕ) (hw : 0 < w)
    (hT : triples (symbolCount q a) < 2^w) (hS : symbolCount q a < 2^w)
    (i : Triple q a) (l : List (Triple q a)) (v : Values 96) (hv : Fits v w) (hf : v 40 < 2)
    (hi : v 29 = i.val) :
    ∃ z, Fits z w ∧ z 40 < 2 ∧ z 37 = (if i ∈ l then (nextSymbol D i).val else v 37) ∧
      Except v z symbolTouched ∧ Changes (commands (l.map (lookSymbol D))) (.start x) w v [] z := by
  induction l generalizing v with
  | nil => exact ⟨v,hv,hf,by simp,fun _ _ => rfl,.skip _⟩
  | cons j l ih =>
    obtain ⟨t,ht,htF,htV,htK,htE⟩ := lookup_symbol D x w hw v hv hf j hT hS
    obtain ⟨z,hz,hzF,hzV,hzK,hzE⟩ := ih t ht htF ((htK 29 (by decide)).trans hi)
    have he : v 29 = j.val ↔ i = j := by rw [hi,Fin.ext_iff]
    refine ⟨z,hz,hzF,?_,fun a ha => (hzK _ ha).trans (htK _ ha),htE.seq hzE⟩
    by_cases h : i = j
    · subst j; simpa [show t 37 = (nextSymbol D i).val by simpa [hi] using htV] using hzV
    · have hJ : v 29 ≠ j.val := fun H => h (he.mp H)
      have ht37 : t 37 = v 37 := by simpa [hJ] using htV
      simpa [List.mem_cons,h,ht37] using hzV

theorem transition_eval (D : Deterministic M) (x : List Bool) (w : ℕ) (hw : 0 < w)
    (hT : triples (symbolCount q a) < 2^w) (hS : symbolCount q a < 2^w)
    (i : Triple q a) (v : Values 96) (hv : Fits v w) (hf : v 40 < 2) (hi : v 29 = i.val) :
    ∃ z, Fits z w ∧ z 40 < 2 ∧ z 37 = (nextSymbol D i).val ∧ Except v z symbolTouched ∧
      Changes (transitionSymbol D) (.start x) w v [] z := by
  obtain ⟨z,hz,hzF,hzV,hzK,hzE⟩ := scan_symbols D x w hw hT hS i (List.finRange _) v hv hf hi
  exact ⟨z,hz,hzF,by simpa using hzV,hzK,hzE⟩

end Grid.Closed.Circuit
