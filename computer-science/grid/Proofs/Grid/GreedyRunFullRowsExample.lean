import Grid.GreedyRunFullRows
import Grid.GreedyRunOrdinary

/-! A concrete nonoptimal feasible answer uses two rows even though a
single rule suffices. This separates the executable format and
feasibility checks from the quantitative optimizer premise. -/
namespace Grid.GreedyRun.FullRows
open ApproxRun Complexity

def trueOne : Truth := ⟨1,[true,true],rfl⟩

private theorem trueOne_meaning (x : Image 1) : trueOne.meaning x := by
  obtain ⟨r,rfl⟩ := (Tripartite.inputRow_bijective 1).2 x
  have H : trueOne.at r = true := by fin_cases r <;> rfl
  exact (meaning_index trueOne r).mpr H

theorem trueOne_opt : Row.dnfOpt trueOne.meaning = 1 := by
  apply Nat.le_antisymm
  · apply Row.dnfOpt_minimal
    refine ⟨1,le_rfl,fun _ _ => none,fun x => ?_⟩
    constructor
    · intro _
      exact ⟨0,fun _ _ h => by contradiction⟩
    · intro _
      exact trueOne_meaning x
  · apply Nat.succ_le_iff.mpr
    by_contra! h
    have H := Row.dnfOpt_feasible trueOne.meaning
    obtain ⟨r,hr,t,ht⟩ := H
    obtain ⟨j,_⟩ := (ht (fun _ => false)).mp (trueOne_meaning _)
    have hj := j.isLt
    omega

def exampleRaw : List Bool := serialize (rows (guardTable trueOne))

/-- A fixed machine that prints the example answer, one bit per step. -/
def exampleMachine : BitMachine :=
  ⟨exampleRaw.length+1,0,(· == Fin.last exampleRaw.length),fun q _ w =>
    ⟨⟨min exampleRaw.length (q.val+1),by omega⟩,.stay,.stay,w,exampleRaw.get? q.val⟩⟩

theorem example_machine : (ordinary exampleMachine 1 2 (guardTable trueOne).bits).1 = some exampleRaw := by
  decide

theorem example_parse :
    readTemplates (guardTable trueOne).arity exampleRaw = some (rows (guardTable trueOne)) :=
  rows_parse _ (by decide)

theorem example_nonoptimal (full : Bool) :
    Feasible (guardTable trueOne) full (rows (guardTable trueOne)) ∧
    Best (guardTable trueOne) full 1 ∧
    (rows (guardTable trueOne)).length = 2 := by
  have H := guard_best trueOne full
  rw [Row.guarded_optimum_eq,trueOne_opt] at H
  exact ⟨rows_feasible _ (by decide) full,H,by decide⟩

end Grid.GreedyRun.FullRows
