import Grid.BudgetRunTablePrice

/-! Full charge from word clauses to the explicit matching table. -/
namespace Grid.BudgetRun
open MatchCost Pipeline Binary Complexity.CookTableau ThreeMatching

def bitMatchingRowsCharge (W K : ℕ) :=
  let A := maxSide K
  bitEdgesCharge W K+bitTableCharge (maxVertices K) (A^3) (7*K+3)+16*(A^3+1)+8*matchingBitCharge K

private theorem matchingPrint_le (cs : List RawClause) :
    (printInstance (solveMeter cs).1).length ≤ (solveMeter cs).2 := by
  unfold solveMeter
  dsimp only
  rw [printInstance_length]
  unfold printCharge
  omega

theorem bitMatchingRows_cost (cs : List WordClause) {W : ℕ}
    (hcs : ∀ c ∈ cs, c.1.1.length ≤ W ∧ c.2.1.1.length ≤ W ∧ c.2.2.1.length ≤ W) :
    (bitMatchingRows cs).visits ≤ bitMatchingRowsCharge W cs.length := by
  let K := cs.length
  let A := maxSide K
  let S := bitEdges cs
  let E := S.value.1
  let X := S.value.2
  let L := setLists X
  let T := bitTable L E.side
  have hw : value E.side = width (sourceFormula cs) := (prepareEdgeMetadata_exact cs).2.2.2
  have ha : value E.side ≤ A := by rw [hw]; simpa [maxSide] using width_bound (sourceFormula cs)
  have he : X.length ≤ A^3 := by
    have H := congrArg List.length (bitEdges_cast_value cs)
    simp only [List.length_map] at H
    change X.length = (accepted (sourceFormula cs)).length at H
    rw [H]
    exact (accepted_length _).trans (Nat.pow_le_pow_left (by rw [← hw]; exact ha) _)
  have hl : ∀ S ∈ L, S.length ≤ 3 := fun S hs => le_of_eq (setLists_row_length X S hs)
  have hb : E.side.length ≤ 7*K+3 := (prepareEdgeMetadata_lengths cs).2.2.2.2
  have hL : L.length ≤ A^3 := (setLists_length X).le.trans he
  have hT : T.2 ≤ bitTableCharge (maxVertices K) (A^3) (7*K+3) :=
    (bitTable_cost L E.side hl).trans (tablePrice_mono (Nat.mul_le_mul_left 3 ha) hL hb)
  have hE : S.visits ≤ bitEdgesCharge W K := bitEdges_cost cs hcs
  have ht := matchingPrint_le (cs.map rawWordClause)
  have hs : (solveMeter (cs.map rawWordClause)).2 ≤ solveCharge K :=
    solveMeter_bound _ (by simp [K])
  have hm : (printBitTable T.1).length ≤ solveCharge K := by
    have H := bitMatchingRows_value cs
    change printBitTable T.1 = _ at H
    rw [H]
    exact ht.trans hs
  have hlen : (printBitTable T.1).length = 2*(T.1.2.size+1)+T.1.1.length := by
    rw [printBitTable_value,printInstance_length]
  have hPrint : printCharge T.1.1.length T.1.2 ≤ 8*matchingBitCharge K := by
    have H : printCharge T.1.1.length T.1.2 ≤ 8*solveCharge K := by unfold printCharge; omega
    exact H.trans (Nat.mul_le_mul_left 8 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
  have hX : 16*(X.length+1) ≤ 16*(A^3+1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right he 1)
  simp only [bitMatchingRows]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hE hT) hX) hPrint

end Grid.BudgetRun
