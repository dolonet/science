import Grid.CookBitMatchingTable
import Grid.BudgetVerifyComplete

/-! Composition through the bit table kernel and the actual budget
verifier. The matching edge enumerator still uses its word/list meter. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau MatchCost

def parseMatchingWords (bits : List Bool) : Option (List RawClause) := do
  let tokens ← decodeTokens bits
  let literals ← (readWords tokens [] false).value
  groupClauses (literals.map asRaw)

theorem parseMatchingWords_value (bits : List Bool) : parseMatchingWords bits = parseBits bits := by
  unfold parseMatchingWords parseBits
  cases decodeTokens bits with
  | none => rfl
  | some tokens =>
    simp only [parse,Option.some_bind]
    rw [← value_nil,← readWords_value]
    simp only [Bind.bind,Option.bind]
    cases (readWords tokens [] false).value <;> rfl

def printBitTable (o : List Bool × ℕ) : List Bool :=
  encodeTokens ((BudgetVerify.checkedDigits o.2).map Token.digit ++ [.sign true]) ++ o.1

theorem printBitTable_value (o : List Bool × ℕ) : printBitTable o = printInstance o := by
  simp [printBitTable,printInstance,BudgetVerify.checkedDigits_eq]

def runBitMatching (bits : List Bool) : Option (List Bool) × ℕ :=
  match parseMatchingWords bits with
  | none => (none,inputCharge bits.length)
  | some cs =>
    let step := solveBitTable cs
    (some (printBitTable step.1),inputCharge bits.length+step.2)

theorem runBitMatching_value (bits : List Bool) : (runBitMatching bits).1 = (printed bits).1 := by
  unfold runBitMatching printed runMeter
  simp only [parseMatchingWords_value]
  cases parseBits bits <;> simp [solveBitTable_value,printBitTable_value]

def compileBitMatching (P : ListedMachine q a) (zero one : Fin a) (input : List Bool) (T : ℕ) :
    Scan (Option (List Bool)) :=
  let step := compileMatchingInput P zero one input T
  let out := runBitMatching step.value
  ⟨out.1,step.visits+out.2⟩

theorem compileBitMatching_value (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    (compileBitMatching P zero one input T).value = (Pipeline.scanPipeline P zero one input T).value := by
  simp [compileBitMatching,runBitMatching_value,compileMatchingInput_value,Pipeline.scanPipeline_value]

theorem compileBitMatching_verified (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) (full : Bool) :
    (∃ s ≤ T, P.toMachine.acceptsAt (inputSymbols zero one input) s) ↔
      ∃ out cert, (compileBitMatching P zero one input T).value = some out ∧
        cert.length ≤ BudgetVerify.cap out.length ∧ (BudgetVerify.runRow full out cert).1 = true := by
  simpa only [compileBitMatching_value] using BudgetVerify.pipeline_runRow P zero one input T full

end Grid.Pipeline.Binary
