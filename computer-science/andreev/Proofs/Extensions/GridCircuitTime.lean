import GridPad
import CircuitWord
import Compiler
import VectorRows

namespace Andreev.Bit

open Andreev.Network Andreev.Lines Andreev.Unroll DG285.Grid

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B}
  {n s : I → ℕ} {c : ∀ i, Circuit (n i) (s i)}

structure GridCircuitTime (x : I → List A) (c : ∀ i, Circuit (n i) (s i)) : Prop where
  word : WordTime x (fun i => circuitWord (forgetColumn (c i)))
  column : WordTime x (fun i => marks (c i).outputColumn.val)

theorem GridCircuitTime.pull [Fintype A] (h : GridCircuitTime x c)
    (r : J → I) (env : WordTime y (fun j => x (r j))) :
    GridCircuitTime y (fun j => c (r j)) :=
  ⟨env.trans (h.word.reindex r), env.trans (h.column.reindex r)⟩

theorem grid_column_time [Fintype A] {m : I → ℕ} {a : ∀ i, RawCircuit (n i) (m i)}
    (h : WordTime x (fun i => circuitWord (a i))) (hs : ∀ i, 2 ≤ s i) (hm : ∀ i, m i ≤ s i) :
    WordTime x (fun i => marks (gridPad (a i) (hs i) (hm i)).outputColumn.val) := by
  have test := (circuitWord_output_time h).equal (WordTime.fixed x (marks 0))
  refine (test.cond (WordTime.fixed x (marks 1)) (WordTime.fixed x (marks 0))).congr
    (fun _ => rfl) ?_
  intro i
  by_cases zero : (a i).output.val = 0 <;> simp [gridPad,zero]

#print axioms GridCircuitTime
#print axioms GridCircuitTime.pull
#print axioms grid_column_time

end Andreev.Bit
