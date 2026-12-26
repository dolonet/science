import Grid.ClosedWidthWord
import Grid.ClosedLoop
import Grid.ClosedGraphSetup

/-! The shared graph/circuit directory enumerates coordinates from
1 through the number of cells in their exact BookTape order. -/
namespace Grid.Closed.Graph
open Register Code Macro CircuitTape ScanDigits

private def cellCompare : Comparison 96 := ⟨![23,93,94],by decide⟩
private instance (i : Slot) : Decidable (cellCompare.Other i) := by unfold cellCompare Comparison.Other; infer_instance

private def cellLoop : RangeLoop 96 := ⟨53,11,cellCompare,by decide,by decide,by decide⟩
private instance (i : Slot) : Decidable (cellLoop.cmp.Other i) := inferInstanceAs (Decidable (cellCompare.Other i))

def cellTouched : List Slot := [53,23,54,93,94]

private def CellInvariant (fixed : Values 96) (_ : ℕ) (v : Values 96) : Prop :=
  ∀ j, j ∉ cellTouched → v j = fixed j

private theorem cell_stable (fixed : Values 96) : cellLoop.Stable (CellInvariant fixed) := by
  intro _ v z hv h j hj
  have hc : j ≠ cellLoop.cur := fun e => hj (e.symm ▸ (by decide : cellLoop.cur ∈ cellTouched))
  have ho : cellLoop.cmp.Other j := fun i e =>
    hj (e ▸ (by fin_cases i <;> decide : cellLoop.cmp.slot i ∈ cellTouched))
  exact (hv j hc ho).trans (h j hj)

private def printCell : Program := copyLimited 53 54 ≫ₛ bumpFixed 54 ≫ₛ prefixBy 54 56

private theorem cell_body (input : Grid.Closed.Tape) (w : ℕ) (fixed : Values 96) (k : ℕ)
    (hk : k ≤ w) (hm : fixed 56 = 2^k-1) :
    cellLoop.Body printCell input w (CellInvariant fixed) (fun n => encode k (n+1)) := by
  intro v hv hK hlt hf
  let a := Function.update v 54 (v 53)
  let b := Function.update a 54 (v 53+1)
  have hc : v 53+1 < 2^w := (Nat.succ_le_of_lt hlt).trans_lt (hv 11)
  have ha := updates_fit hv 54 (v 53) (hv 53)
  have hb := updates_fit ha 54 (v 53+1) hc
  have haE := copy_changes input w v (i:=53) (j:=54) (by decide)
  have hbE : Changes (bumpFixed 54) input w a [] b := by
    simpa [a,b] using inc_changes input w a ha 54 (by simpa [a] using hc)
  have hM : b 56 = 2^k-1 := by simpa [a,b,hm] using hK 56 (by decide)
  refine ⟨b,hb,?_,by simp [cellLoop,a,b],by simp [cellLoop,a,b],?_,?_⟩
  · intro j hj
    have ne : j ≠ 54 := fun eq => hj (eq.symm ▸ (by decide : (54 : Slot) ∈ cellTouched))
    simpa [a,b,ne] using hK j hj
  · simpa [cellLoop,cellCompare,a,b] using hf
  · exact haE.seq (hbE.seq (by
      simpa [b,cellLoop] using prefixBy_changes input w k b hb (i:=54) (j:=56) (by decide) hk hM))

theorem finRange_values (n : ℕ) : (List.finRange n).map Fin.val = List.range' 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.concat_eq_append,List.map_append,List.map_map,List.range'_1_concat,← ih,zero_add]
    rfl

theorem pointBits_range (n k : ℕ) (h : k = ScanDigits.width n) :
    (List.range' 0 n).bind (fun i => encode k (i+1)) = pointBits n (RowBridge.points n) := by
  rw [h,RowBridge.directory_fields,← finRange_values,List.map_bind]
  rfl

theorem cells_changes (input : Grid.Closed.Tape) (w : ℕ) (v : Values 96) (hv : Fits v w) (hw : 0 < w)
    (k : ℕ) (hk : k ≤ w) (hK : k = ScanDigits.width (v 11)) (hm : v 56 = 2^k-1) (hf : v 23 < 2) :
    ∃ z, Fits z w ∧ z 23 = 0 ∧
      (∀ j, j ∉ cellTouched → z j = v j) ∧
      Changes (Print.cells printer 11 53 23 93 94) input w v (pointBits (v 11) (RowBridge.points (v 11))) z := by
  let a := Function.update v 53 0
  have ha := updates_fit hv 53 0 (Nat.two_pow_pos w)
  have haC : a cellLoop.cur = 0 := by simp [cellLoop,a]
  have haL : a cellLoop.limit = v 11 := by simp [cellLoop,a]
  have haF : a cellLoop.cmp.flag < 2 := by simpa [cellLoop,cellCompare,a] using hf
  have haK : CellInvariant v 0 a := by
    intro j hj
    have ne : j ≠ 53 := fun he => hj (he.symm ▸ (by decide : (53 : Slot) ∈ cellTouched))
    simp [a,ne]
  obtain ⟨z,hz,hzI,_,_,hzF,hzE⟩ := cellLoop.program_changes printCell input w hw
    (CellInvariant v) (cell_stable v) _ (cell_body input w v k hk hm) a ha haK (by rw [haC]; omega) haF
  rw [haC,haL,Nat.sub_zero,pointBits_range _ _ hK] at hzE
  exact ⟨z,hz,hzF,hzI,(erase_changes input w v 53).seq hzE⟩

end Grid.Closed.Graph
