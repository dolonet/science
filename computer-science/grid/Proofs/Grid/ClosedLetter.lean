import Grid.ClosedDigitMeaning

/-! Check one work cell in the actual edge controller. The previous
source cell is read only when this position is not the rewritten one. -/
namespace Grid.Closed.Graph
open Register Code Macro

def encodedCell (v : Values 96) (t i : Slot) := (v t / (v 5^(v 6-1-v i))) % v 5

def letterStep (write : ℕ) : Program := digit 37 33 22 ≫ₛ testEq 40 22 28 ≫ₛ
  ifPred 40 (install 36 write) (digit 36 29 22) ≫ₛ testEq 41 36 37

def letterTouched : List Slot := [36,37,38,39,40,41,43,44,81,82,83,84,85,87,88,90,92,93,94]

private def compareLetter (last : Bool) : Comparison 96 :=
  if last then ⟨![41,93,94],by decide⟩ else ⟨![40,93,94],by decide⟩

private instance (i : Slot) (p : Bool) : Decidable ((compareLetter p).Other i) := by
  unfold Comparison.Other
  infer_instance

private theorem keepDigit {j : Slot} {d : Slot} (h : j ∉ letterTouched) (hd : d = 36 ∨ d = 37) :
    j ∉ digitClobbered d := by
  rcases hd with rfl | rfl <;> simp only [digitClobbered,letterTouched,List.mem_cons,List.mem_singleton] at h ⊢ <;> tauto

private theorem keepCompare {j : Slot} (h : j ∉ letterTouched) (p : Bool) : (compareLetter p).Other j := by
  intro k he
  apply h
  rw [he]
  cases p <;> fin_cases k <;> simp [compareLetter,letterTouched]

theorem letter_step_changes (input : Grid.Closed.Tape) (w : ℕ) (v : Values 96) (hv : Fits v w) (hw : 0 < w)
    (write : ℕ) (hwrite : write < 2^w) (hpow : v 5^(v 6-1-v 22) < 2^w)
    (h40 : v 40 < 2) (h41 : v 41 < 2) (h92 : v 92 < 2) :
    ∃ z : Values 96, Fits z w ∧ z 40 < 2 ∧ z 92 < 2 ∧
      z 41 = (decide (encodedCell v 33 22 = if v 22 = v 28 then write else encodedCell v 29 22)).toNat ∧
      (∀ j, j ∉ letterTouched → z j = v j) ∧ Changes (letterStep write) input w v [] z := by
  obtain ⟨a,ha,ha92,ha37,haK,haE⟩ := digit_changes input w v hv hw 2 h92 hpow
  change a 37 = encodedCell v 33 22 at ha37
  have ha40 : a 40 < 2 := (haK 40 (by decide)) ▸ h40
  obtain ⟨b,⟨hb,hb40,hbK⟩,hbE⟩ := (compareLetter false).checkEQ_changes input w a ha hw ha40
    (a := 22) (b := 28) (by decide) (by decide)
  change Changes (testEq 40 22 28) input w a [] b at hbE
  have hB (j : Slot) (h : j ∉ letterTouched) : b j = v j :=
    (hbK j (keepCompare h false)).trans (haK j (keepDigit h (Or.inr rfl)))
  have hb92 : b 92 < 2 := (hbK 92 (by decide)) ▸ ha92
  have hb41 : b 41 < 2 := by rw [hbK 41 (by decide),haK 41 (by decide)]; exact h41
  have hb37 : b 37 = encodedCell v 33 22 := (hbK 37 (by decide)).trans ha37
  have hB40 : b 40 = (decide (v 22 = v 28)).toNat := by
    change b 40 = (decide (a 22 = a 28)).toNat at hb40
    simpa [haK 22 (by decide),haK 28 (by decide)] using hb40
  let want := if v 22 = v 28 then write else encodedCell v 29 22
  have hC : ∃ c : Values 96, Fits c w ∧ c 40 < 2 ∧ c 41 < 2 ∧ c 92 < 2 ∧
      c 36 = want ∧ c 37 = encodedCell v 33 22 ∧ (∀ j, j ∉ letterTouched → c j = v j) ∧
      Changes (ifPred 40 (install 36 write) (digit 36 29 22)) input w b [] c := by
    by_cases h : v 22 = v 28
    · let c := Function.update b 36 write
      have hu40 : c 40 < 2 := by simp [c,hB40,h]
      have hu41 : c 41 < 2 := by simpa [c] using hb41
      have hu92 : c 92 < 2 := by simpa [c] using hb92
      refine ⟨c,updates_fit hb 36 _ hwrite,hu40,hu41,hu92,by simp [c,want,h],by simpa [c] using hb37,?_,?_⟩
      · intro j hj
        have he : j ≠ 36 := fun e => hj (e.symm ▸ (by decide : (36 : Slot) ∈ letterTouched))
        simp [c,he,hB j hj]
      · exact branch_flag input w b hw 40 true (by simpa [h] using hB40) _ _ (install_changes input w b 36 write hwrite)
    · have hpb : b 5^(b 6-1-b 22) < 2^w := by rw [hB 5 (by decide),hB 6 (by decide),hB 22 (by decide)]; exact hpow
      obtain ⟨c,hc,hc92,hc36,hcK,hcE⟩ := digit_changes input w b hb hw 1 hb92 hpb
      have hc40 : c 40 < 2 := by rw [hcK 40 (by decide),hB40]; exact flag_lt_two _
      have hc41 : c 41 < 2 := (hcK 41 (by decide)) ▸ hb41
      have hc37 : c 37 = encodedCell v 33 22 := (hcK 37 (by decide)).trans hb37
      have hc36' : c 36 = want := by
        simpa [want,h,encodedCell,hB 5 (by decide),hB 6 (by decide),hB 22 (by decide),hB 29 (by decide)] using hc36
      refine ⟨c,hc,hc40,hc41,hc92,hc36',hc37,fun j hj =>
        (hcK j (keepDigit hj (Or.inl rfl))).trans (hB j hj),?_⟩
      exact branch_flag input w b hw 40 false (by simpa [h] using hB40) _ _ hcE
  obtain ⟨c,hc,hc40,hc41,hc92,hc36,hc37,hcK,hcE⟩ := hC
  obtain ⟨z,⟨hz,hz41,hzK⟩,hzE⟩ := (compareLetter true).checkEQ_changes input w c hc hw hc41
    (a := 36) (b := 37) (by decide) (by decide)
  change z 41 = (decide (c 36 = c 37)).toNat at hz41
  change Changes (testEq 41 36 37) input w c [] z at hzE
  refine ⟨z,hz,(hzK 40 (by decide)) ▸ hc40,(hzK 92 (by decide)) ▸ hc92,?_,?_,haE.seq (hbE.seq (hcE.seq hzE))⟩
  · have hs : (c 36 = c 37) ↔ encodedCell v 33 22 = want := by rw [hc36,hc37,eq_comm]
    simpa [hs,want] using hz41
  · intro j hj
    exact (hzK j (keepCompare hj true)).trans (hcK j hj)

end Grid.Closed.Graph
