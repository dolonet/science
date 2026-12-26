import Grid.BudgetRunEdgeSource
import Grid.BudgetRunCompose

/-! The matching reducer now feeds the binary edge enumeration
directly from the emitted word clauses. -/
namespace Grid.BudgetRun
open MatchCost Pipeline Binary Complexity.CookTableau ThreeMatching

def bitMatchingRows (cs : List WordClause) : Scan (List Bool) :=
  let step := bitEdges cs
  let L := step.value.2
  let table := bitTable (setLists L) step.value.1.side
  ⟨printBitTable table.1,step.visits+table.2+16*(L.length+1)+printCharge table.1.1.length table.1.2⟩

private theorem table_cast {a b : ℕ} (h : a = b) (xs : List (Triple a)) (budget : List Bool) :
    (bitTable (setLists xs) budget).1 = (bitTable (setLists (xs.map (castTriple h))) budget).1 := by
  subst b
  change (bitTable (setLists xs) budget).1 = (bitTable (setLists (xs.map id)) budget).1
  rw [List.map_id]

theorem bitMatchingRows_value (cs : List WordClause) :
    (bitMatchingRows cs).value = printInstance (solveMeter (cs.map rawWordClause)).1 := by
  let step := bitEdges cs
  let h := (prepareEdgeMetadata_exact cs).2.2.2
  let w := step.value.1.side
  let L := step.value.2
  change printBitTable (bitTable (setLists L) w).1 = _
  rw [printBitTable_value,table_cast h,bitEdges_cast_value cs,bitTable_value]
  change printInstance (tableMeter blockPart (setLists (accepted (sourceFormula cs))) (value w)).1 = _
  have hw : value w = width (sourceFormula cs) := h
  rw [hw]
  simp only [solveMeter,edgeMeter_value,sourceFormula]

def compileBudgetRows (P : ListedMachine q a) (zero one : Fin a) (input : List Bool) (T : ℕ) :
    Scan (List Bool) :=
  let words := compileWordClauses P zero one input T
  let table := bitMatchingRows words.value.clauses
  ⟨table.value,words.visits+table.visits⟩

theorem compileBudgetRows_value (P : ListedMachine q a) (zero one : Fin a) (input : List Bool)
    (T : ℕ) :
    some (compileBudgetRows P zero one input T).value = (compileBitMatching P zero one input T).value := by
  have H := compileWordClauses_correct P zero one input T
  dsimp only at H
  simp only [compileBudgetRows,bitMatchingRows_value,H.2,compileBitMatching_value,scanPipeline_value]
  rw [(printed_stream (emit P zero one input T)).1,solveMeter_value]
  simp only [parsed]

theorem compileBudgetRows_verified (P : ListedMachine q a) (zero one : Fin a) (input : List Bool)
    (T : ℕ) (full : Bool) :
    let out := (compileBudgetRows P zero one input T).value
    (∃ s ≤ T, P.toMachine.acceptsAt (inputSymbols zero one input) s) ↔
      ∃ cert, cert.length ≤ BudgetVerify.cap out.length ∧ (BudgetVerify.runRow full out cert).1 = true := by
  dsimp only
  rw [compileBitMatching_verified P zero one input T full]
  simp only [← compileBudgetRows_value P zero one input T,Option.some.injEq]
  constructor
  · rintro ⟨out,cert,he,hc,hv⟩
    rw [← he] at hc hv
    exact ⟨cert,hc,hv⟩
  · rintro ⟨cert,hc,hv⟩
    exact ⟨_,cert,rfl,hc,hv⟩

end Grid.BudgetRun
