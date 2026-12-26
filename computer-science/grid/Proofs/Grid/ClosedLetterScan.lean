import Grid.ClosedLetter

/-! Scan every work cell in order and preserve the encoded configurations.
A retained flag records the conjunction over the cells already seen. -/
namespace Grid.Closed.Graph
open Register Code Macro

def sameCell (v : Values 96) (write i : ℕ) : Prop :=
  (v 33 / v 5^(v 6-1-i)) % v 5 = (if i = v 28 then write else (v 29 / v 5^(v 6-1-i)) % v 5)

instance (v : Values 96) (write i : ℕ) : Decidable (sameCell v write i) := by unfold sameCell; infer_instance

def allCells (v : Values 96) (write n : ℕ) : Prop := ∀ i : Fin n, sameCell v write i.val

instance (v : Values 96) (write n : ℕ) : Decidable (allCells v write n) := by unfold allCells; infer_instance

private theorem allCells_succ (v : Values 96) (write n : ℕ) :
    allCells v write (n+1) ↔ allCells v write n ∧ sameCell v write n := by
  constructor
  · intro h
    exact ⟨fun i => h i.castSucc,h (Fin.last n)⟩
  · rintro ⟨h,l⟩ i
    by_cases hi : i.val < n
    · exact h ⟨i.val,hi⟩
    · have he : i.val = n := by have := i.isLt; omega
      rwa [he]

def scanTouched : List Slot := 22::23::letterTouched

private def workCompare : Comparison 96 := ⟨![23,93,94],by decide⟩
private instance (i : Slot) : Decidable (workCompare.Other i) := by unfold Comparison.Other; infer_instance

private def workLoop : RangeLoop 96 := ⟨22,6,workCompare,by decide,by decide,by decide⟩

private instance (i : Slot) : Decidable (workLoop.cmp.Other i) :=
  inferInstanceAs (Decidable (workCompare.Other i))

private def Inv (initial : Values 96) (write seen : ℕ) (v : Values 96) : Prop :=
  (∀ j, j ∉ scanTouched → v j = initial j) ∧ v 40 < 2 ∧ v 92 < 2 ∧
    v 41 = (decide (allCells initial write seen)).toNat

private theorem work_stable (initial : Values 96) (write : ℕ) : workLoop.Stable (Inv initial write) := by
  intro seen v u h ⟨hK,h40,h92,h41⟩
  refine ⟨?_,(h 40 (by decide) (by decide)) ▸ h40,(h 92 (by decide) (by decide)) ▸ h92,(h 41 (by decide) (by decide)) ▸ h41⟩
  intro j hj
  have hC : j ≠ workLoop.cur := fun e => hj (e.symm ▸ (by decide : workLoop.cur ∈ scanTouched))
  have hO : workLoop.cmp.Other j := fun k e => hj (e ▸ (by fin_cases k <;> decide : workLoop.cmp.slot k ∈ scanTouched))
  exact (h j hC hO).trans (hK j hj)

private theorem work_body (initial : Values 96) (write : ℕ) (input : Grid.Closed.Tape) (w : ℕ) (hw : 0 < w)
    (hwrite : write < 2^w) (hbase : 0 < initial 5) (hpower : initial 5^initial 6 < 2^w) :
    workLoop.Body (ifPred 41 (letterStep write) .skip) input w (Inv initial write) (fun _ => []) := by
  intro v hv hInv _ _
  change Inv initial write (v 22) v at hInv
  obtain ⟨hK,h40,h92,h41⟩ := hInv
  by_cases hall : allCells initial write (v 22)
  · have hF : v 41 = true.toNat := by simpa [hall] using h41
    have hpow : v 5^(v 6-1-v 22) < 2^w := by
      rw [hK 5 (by decide),hK 6 (by decide)]
      exact (Nat.pow_le_pow_right hbase ((Nat.sub_le ..).trans (Nat.sub_le ..))).trans_lt hpower
    obtain ⟨u,hu,hu40,hu92,hu41,huK,huE⟩ := letter_step_changes input w v hv hw write hwrite hpow h40 (hF.symm ▸ flag_lt_two true) h92
    have ht (j : Slot) (hj : j ∉ scanTouched) : u j = initial j :=
      (huK j (fun e => hj (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)))).trans (hK j hj)
    have heq : u 41 = (decide (allCells initial write (v 22+1))).toNat := by
      simp only [allCells_succ,hall,true_and]
      simpa only [sameCell,encodedCell,hK 5 (by decide),hK 6 (by decide),hK 28 (by decide),
        hK 29 (by decide),hK 33 (by decide)] using hu41
    refine ⟨u,hu,⟨ht,hu40,hu92,heq⟩,huK 22 (by decide),huK 6 (by decide),?_,?_⟩
    · change u 23 < 2
      rwa [huK 23 (by decide)]
    · exact branch_flag input w v hw 41 true hF _ _ huE
  · have hF : v 41 = false.toNat := by simpa [hall] using h41
    have heq : v 41 = (decide (allCells initial write (v 22+1))).toNat := by
      simpa [allCells_succ,hall] using hF
    refine ⟨v,hv,⟨hK,h40,h92,heq⟩,rfl,rfl,?_,branch_flag input w v hw 41 false hF _ _ (.skip _)⟩
    assumption

theorem letterCheck_changes (input : Grid.Closed.Tape) (w : ℕ) (v : Values 96) (hv : Fits v w) (hw : 0 < w)
    (write : ℕ) (hwrite : write < 2^w) (hbase : 0 < v 5) (hpower : v 5^v 6 < 2^w)
    (h23 : v 23 < 2) (h40 : v 40 < 2) (h41 : v 41 < 2) (h92 : v 92 < 2) :
    ∃ z : Values 96, Fits z w ∧ z 40 < 2 ∧ z 92 < 2 ∧ z 23 = 0 ∧ z 22 = v 6 ∧
      z 41 = (decide (allCells v write (v 6))).toNat ∧
      (∀ j, j ∉ scanTouched → z j = v j) ∧ Changes (letterCheck write) input w v [] z := by
  let a := Function.update v 22 0
  let b := Function.update a 41 1
  have ha := updates_fit hv 22 0 (Nat.two_pow_pos w)
  have hb := updates_fit ha 41 1 (below_pow w hw)
  have hE := erase_changes input w v 22
  have hf₁ : a 41 < 2 := by simpa [a] using h41
  have hF := setPred_changes input w a 41 true hw ha hf₁
  have hbC : b workLoop.cur = 0 := by simp [a,b,workLoop]
  have hbL : b workLoop.limit = v 6 := by simp [a,b,workLoop]
  have hbF : b workLoop.cmp.flag < 2 := by simpa [a,b,workLoop,workCompare] using h23
  have hB : Inv v write (b workLoop.cur) b := by
    have h₀ : allCells v write 0 := fun i => Fin.elim0 i
    refine ⟨?_,?_,?_,?_⟩
    · intro j hj
      have h22 : j ≠ 22 := fun e => hj (e.symm ▸ (by decide : (22 : Slot) ∈ scanTouched))
      have h41' : j ≠ 41 := fun e => hj (e.symm ▸ (by decide : (41 : Slot) ∈ scanTouched))
      simp [a,b,h22,h41']
    · simpa [a,b] using h40
    · simpa [a,b] using h92
    · change b 41 = (decide (allCells v write (b workLoop.cur))).toNat
      rw [hbC]
      simp [h₀,b]
  have hp := work_body v write input w hw hwrite hbase hpower
  obtain ⟨z,hz,hZ,hz22,hz6,hz23,hzE⟩ := workLoop.program_changes _ input w hw _
    (work_stable v write) _ hp b hb hB (by rw [hbC]; omega) hbF
  rw [hbL] at hZ hz22 hz6
  obtain ⟨hZK,hZ40,hZ92,hZ41⟩ := hZ
  have hnil (a : List ℕ) : a.bind (fun _ => ([] : List Bool)) = [] := by induction a <;> simp [List.bind, *]
  rw [hnil] at hzE
  exact ⟨z,hz,hZ40,hZ92,hz23,hz22,hZ41,hZK,hE.seq (hF.seq hzE)⟩

end Grid.Closed.Graph
