import Grid.ClosedArithmeticSequence
import Grid.ClosedGraphBlank
import Grid.ClosedBootWords

/-! Compute the graph label radices and reference counts using the
literal arithmetic commands of the fixed transducer. -/
namespace Grid.Closed.Graph
open Register Code Macro LogGraph

def graphParams (M : LogGraph.Machine q a) : List Assign :=
  [.literal 4 q,.literal 5 a,.literal 46 M.factor,.times 6 46 3,.power 7 5 6,
   .times 8 6 7,.times 9 1 8,.times 10 4 9,.up 10,
   .copy 12 10,.up 12,.up 12,.copy 11 12,.up 11,
   .literal 46 M.blank.val,.copy 47 6,.zero 48]

def graphStart (M : LogGraph.Machine q a) : List Assign :=
  [.literal 46 M.initial.val,.times 13 46 9,.plus 13 48,.up 13]

def configure (M : LogGraph.Machine q a) : Program :=
  Assign.before (graphParams M) (repeatPositive 47 blankStep ≫ₛ
    Assign.executable (graphStart M))

private theorem model_at (v : Values 96) (c : Assign) (j : Slot) :
    c.model v j = if j = c.target then c.value v else v j := by
  by_cases h : j = c.target
  · subst j; simp [Assign.model]
  · simp [Assign.model,h]

def BeforeBlank (M : LogGraph.Machine q a) (n : ℕ) (v : Values 96) : Prop :=
  PairRegisters M n v ∧ v 10 = vertexCount M n ∧ v 11 = vertexCount M n+3 ∧
  v 12 = vertexCount M n+2 ∧ v 46 = M.blank.val ∧ v 47 = workSize M n ∧ v 48 = 0

def Configured (M : LogGraph.Machine q a) (n : ℕ) (v : Values 96) : Prop :=
  PairRegisters M n v ∧ v 10 = vertexCount M n ∧ v 11 = vertexCount M n+3 ∧
  v 12 = vertexCount M n+2 ∧ v 13 = (startLabel M n).val

theorem graphParams_values (M : LogGraph.Machine q a) (bits : List Bool) :
    BeforeBlank M bits.length (Assign.values (graphParams M) (BootValues bits)) := by
  simp [BeforeBlank,PairRegisters,Radices,Assign.values,graphParams,model_at,Assign.target,Assign.value,
    BootValues,workSize,vertexCount,configCount,width_size,Nat.add_assoc]

theorem graphParams_fits (M : LogGraph.Machine q a) (bits : List Bool) (w : ℕ)
    (bounds : MainBounds M bits.length w) :
    Assign.fitsScript w (graphParams M) (BootValues bits) := by
  have H := bounds.rows
  unfold vertexCount configCount at H
  have le : q * ((bits.length + 2) * (workSize M bits.length * a ^ workSize M bits.length)) + 1 + 1 < 2^w := by omega
  have l := M.blank.isLt.trans bounds.alphabet
  have hh : q*((bits.length+2)*(workSize M bits.length*a^workSize M bits.length)) < 2^w := by omega
  obtain ⟨_,_,hQ,hA,_,hW,hP,hU,hD,hF⟩ := bounds
  change _ ∧ _ ∧ _
  simp [graphParams,Assign.fitsScript,Assign.safe,Assign.addresses,mathScratch,model_at,Assign.target,
    Assign.value,BootValues,workSize,vertexCount,configCount,width_size,Nat.add_assoc] at *
  repeat' constructor
  all_goals first | assumption | omega

def graphParamTouched : List Slot := [4,5,6,7,8,9,10,11,12,46,47,48]

theorem graphParams_keep (M : LogGraph.Machine q a) (v : Values 96) (j : Slot)
    (hj : j ∉ graphParamTouched) : Assign.values (graphParams M) v j = v j := by
  simp only [graphParamTouched,List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
  simp [graphParams,Assign.values,model_at,Assign.target,hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.1,hj.2.2.2.2.1,
    hj.2.2.2.2.2.1,hj.2.2.2.2.2.2.1,hj.2.2.2.2.2.2.2.1,hj.2.2.2.2.2.2.2.2.1,hj.2.2.2.2.2.2.2.2.2.1,
    hj.2.2.2.2.2.2.2.2.2.2.1,hj.2.2.2.2.2.2.2.2.2.2.2]

theorem transfer_params (M : LogGraph.Machine q a) (n : ℕ) {u v : Values 96}
    (h : MainEq u v) (hv : BeforeBlank M n v) : BeforeBlank M n u := by
  simpa only [BeforeBlank,PairRegisters,Radices,h 2 (by decide),h 5 (by decide),h 6 (by decide),
    h 7 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide),h 11 (by decide),
    h 12 (by decide),h 46 (by decide),h 47 (by decide),h 48 (by decide)] using hv

theorem graphStart_values (M : LogGraph.Machine q a) (n : ℕ) (v : Values 96)
    (h9 : v 9 = (n+2)*(workSize M n*a^workSize M n))
    (h48 : v 48 = blankWord a M.blank.val (workSize M n)) :
    Assign.values (graphStart M) v 13 = (startLabel M n).val := by
  simp [graphStart,Assign.values,model_at,Assign.target,Assign.value,h9,h48,startLabel_spec]

theorem graphStart_fits (M : LogGraph.Machine q a) (n w : ℕ) (v : Values 96)
    (bounds : MainBounds M n w)
    (h9 : v 9 = (n+2)*(workSize M n*a^workSize M n))
    (h48 : v 48 = blankWord a M.blank.val (workSize M n)) :
    Assign.fitsScript w (graphStart M) v := by
  have H := (startLabel M n).isLt.trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) bounds.rows)
  rw [startLabel_spec] at H
  have hI := M.initial.isLt.trans bounds.states
  simp [graphStart,Assign.fitsScript,Assign.safe,Assign.addresses,mathScratch,model_at,Assign.target,
    Assign.value,h9,h48]
  exact ⟨hI,by omega,by omega,H⟩

theorem graphStart_keep (M : LogGraph.Machine q a) (v : Values 96) (j : Slot)
    (h13 : j ≠ 13) (h46 : j ≠ 46) : Assign.values (graphStart M) v j = v j := by
  simp [graphStart,Assign.values,model_at,Assign.target,h13,h46]

end Grid.Closed.Graph
