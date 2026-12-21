import GridCircuitTime
import GridCompareTime
import FixedTests

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Grid

theorem GridCircuitTime.cell {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {n s : I → ℕ} {c : ∀ i, Circuit (n i) (s i)} {a j : ∀ i, Fin (s i)}
    (h : GridCircuitTime x c)
    (ha : ValueTime x (fun i => Numbering.fin (s i)) a)
    (hj : ValueTime x (fun i => Numbering.fin (s i)) j) (b : Bool) (r : Record) :
    WordTime x (fun i => [truthBit (
      (a i = j i → Legal ((c i).node (j i)) r ∧ b = r.result) ∧
      Compare (j i) (a i) b r ((c i).node (j i)) ∧
      (a i = (c i).output → j i = (c i).outputColumn → b = true))]) := by
  have out : ValueTime x (fun i => Numbering.fin (s i)) (fun i => (c i).output) :=
    circuitWord_output_time h.word
  have col : ValueTime x (fun i => Numbering.fin (s i)) (fun i => (c i).outputColumn) :=
    h.column
  have check := grid_legal_time (c := c) (j := j) h.word hj r
  have cmp := grid_compare_time (c := c) (a := a) (j := j) h.word ha hj b r
  exact ((ha.eq hj).truthImplies (check.truthAnd (WordTime.fixed x [truthBit (b = r.result)]))).truthAnd
    (cmp.truthAnd ((ha.eq out).truthImplies
      ((hj.eq col).truthImplies (WordTime.fixed x [truthBit (b = true)]))))

#print axioms GridCircuitTime.cell

end Andreev.Bit
