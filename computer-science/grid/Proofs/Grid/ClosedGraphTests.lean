import Grid.ClosedLetterScan

/-! Inspect the constant fields of a machine instruction and compare
its two head moves in the actual graph transducer. -/
namespace Grid.Closed.Graph
open Register Code Macro LogGraph

def testRegisters : List Slot := [40,42,91,93,94]

def graphTest : Comparison 96 := ⟨![40,93,94],by decide⟩

instance (i : Slot) : Decidable (graphTest.Other i) := by unfold graphTest Comparison.Other; infer_instance

private theorem cmp_of_other (j : Slot) (h : j ∉ testRegisters) : graphTest.Other j := by
  intro k e
  apply h
  rw [e]
  fin_cases k <;> decide

def TestResult (v u : Values 96) (w : ℕ) (b : Bool) : Prop :=
  Fits u w ∧ u 40 = b.toNat ∧ ∀ j, j ∉ testRegisters → u j = v j

theorem test_const_changes (input : Grid.Closed.Tape) (w : ℕ) (v : Values 96) (hv : Fits v w)
    (hw : 0 < w) (hf : v 40 < 2) (i : Slot) (hi : i ∉ testRegisters) (n : ℕ) (hn : n < 2^w) :
    ∃ u : Values 96, TestResult v u w (decide (v i = n)) ∧ Changes (testConst 40 i n) input w v [] u := by
  let c := Function.update v 91 n
  have hc := updates_fit hv 91 n hn
  have hC := install_changes input w v 91 n hn
  have hcF : c graphTest.flag < 2 := by simpa [c,graphTest] using hf
  obtain ⟨u,⟨hu,huF,huK⟩,huE⟩ :=
    graphTest.checkEQ_changes input w c hc hw hcF (cmp_of_other i hi) (by decide : graphTest.Other 91)
  have he : i ≠ 91 := fun h => hi (h.symm ▸ (by decide : (91 : Slot) ∈ testRegisters))
  refine ⟨u,⟨hu,?_,?_⟩,hC.seq huE⟩
  · simpa [c,he] using huF
  · intro j hj
    have hj' : j ≠ 91 := fun e => hj (e.symm ▸ (by decide : (91 : Slot) ∈ testRegisters))
    simpa [c,hj'] using huK j (cmp_of_other j hj)

def moved : Move → ℕ → ℕ → Prop
  | .left,i,j => j+1=i
  | .stay,i,j => j=i
  | .right,i,j => j=i+1

instance (d : Move) (a b : ℕ) : Decidable (moved d a b) := by cases d <;> unfold moved <;> infer_instance

theorem moved_iff {n : ℕ} (d : Move) (i j : Fin n) : moved d i.val j.val ↔ headStep d i j := by
  cases d
  · rfl
  · exact ⟨Fin.ext,congrArg Fin.val⟩
  · rfl

private theorem moved_inc_changes (input : Grid.Closed.Tape) (w : ℕ) (v : Values 96) (hv : Fits v w)
    (hw : 0 < w) (hf : v 40 < 2) (keep bump : Slot) (hk : keep ∉ testRegisters) (hb : bump ∉ testRegisters)
    (hB : v bump+1 < 2^w) :
    ∃ u : Values 96, TestResult v u w (decide (v keep = v bump+1)) ∧
      Changes (cp 42 bump ≫ₛ inc 42 ≫ₛ testEq 40 keep 42) input w v [] u := by
  have hb' : bump ≠ 42 := fun e => hb (e.symm ▸ (by decide : (42 : Slot) ∈ testRegisters))
  have hk' : keep ≠ 42 := fun e => hk (e.symm ▸ (by decide : (42 : Slot) ∈ testRegisters))
  let a := Function.update v 42 (v bump)
  let c := Function.update a 42 (v bump+1)
  have ha := updates_fit hv 42 (v bump) (hv bump)
  have hc := updates_fit ha 42 (v bump+1) hB
  have hA : Changes (cp 42 bump) input w v [] a := by
    simpa [cp,a,Ne.symm hb'] using copy_changes input w v hb'
  have hC : Changes (inc 42) input w a [] c := by
    simpa [inc,a,c] using inc_changes input w a ha 42 (by simpa [a] using hB)
  have hcF : c graphTest.flag < 2 := by simpa [a,c,graphTest] using hf
  obtain ⟨u,⟨hu,huF,huK⟩,huE⟩ :=
    graphTest.checkEQ_changes input w c hc hw hcF (cmp_of_other keep hk) (by decide : graphTest.Other 42)
  refine ⟨u,⟨hu,?_,?_⟩,hA.seq (hC.seq huE)⟩
  · simpa [a,c,hk'] using huF
  · intro j hj
    have hj' : j ≠ 42 := fun e => hj (e.symm ▸ (by decide : (42 : Slot) ∈ testRegisters))
    simpa [a,c,hj'] using huK j (cmp_of_other j hj)

theorem move_changes (input : Grid.Closed.Tape) (w : ℕ) (v : Values 96) (hv : Fits v w)
    (hw : 0 < w) (hf : v 40 < 2) (i j : Slot) (hi : i ∉ testRegisters) (hj : j ∉ testRegisters)
    (hI : v i+1 < 2^w) (hJ : v j+1 < 2^w) (d : Move) :
    ∃ u : Values 96, TestResult v u w (decide (moved d (v i) (v j))) ∧
      Changes (moveOK 40 i j d) input w v [] u := by
  cases d with
  | left => simpa [moved,moveOK,eq_comm] using moved_inc_changes input w v hv hw hf i j hi hj hJ
  | stay =>
    obtain ⟨u,⟨hu,huF,huK⟩,huE⟩ := graphTest.checkEQ_changes input w v hv hw hf (cmp_of_other i hi) (cmp_of_other j hj)
    exact ⟨u,⟨hu,by simpa only [moved,eq_comm] using huF,fun k hk => huK k (cmp_of_other k hk)⟩,huE⟩
  | right => exact moved_inc_changes input w v hv hw hf j i hj hi hI

end Grid.Closed.Graph
