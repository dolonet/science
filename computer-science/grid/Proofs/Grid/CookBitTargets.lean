import Grid.CookBitSignedCost

/-! Composition from the compiled word clauses to both theorem targets.
The matching solver still uses its own mixed word/list meter. -/
namespace Grid.Pipeline.Binary
open Complexity.Stream Complexity.CookTableau MatchCost

def compileTable (P : ListedMachine q a) (zero one : Fin a) (input : List Bool) (T : ℕ) :
    Scan (Option (List Bool)) :=
  let step := compileMatchingInput P zero one input T
  let ans := printed step.value
  ⟨ans.1,step.visits+ans.2⟩

theorem compileTable_value (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    (compileTable P zero one input T).value = (printed (transmit (emit P zero one input T))).1 := by
  simp [compileTable,compileMatchingInput_value]

theorem compileTable_cost (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    (compileTable P zero one input T).visits ≤
      compileInputCharge q a P.instructions.length input.length T+
        totalCharge (transmit (emit P zero one input T)).length := by
  unfold compileTable
  dsimp only
  rw [compileMatchingInput_value]
  exact Nat.add_le_add (compileMatchingInput_visits P zero one input T) (serialized_time_bound _)

theorem compileTable_decoded (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    let F := parsed (emit P zero one input T)
    (compileTable P zero one input T).value.bind readOutput =
      some ((ThreeMatching.generatedRow F).1,ThreeMatching.generatedRowBits F,
        (ThreeMatching.generatedRow F).2.2) := by
  rw [compileTable_value]
  exact output_table _

theorem source_two_binary_targets (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    let out := emit P zero one input T
    let m := out.variableCount
    let k := out.clauses.length
    let F := parsed out
    let accepted := ∃ s ≤ T, P.toMachine.acceptsAt (inputSymbols zero one input) s
    (decodeStream (compileSignedInput P zero one input T).value =
      some (m+k+3,tape (recordsFormula out.formula)) ∧
      realizes (m+k+3) 2 2 3 (m+k+4) (recordsFormula out.formula) (¬accepted)) ∧
    ((compileTable P zero one input T).value.bind readOutput =
      some ((ThreeMatching.generatedRow F).1,ThreeMatching.generatedRowBits F,
        (ThreeMatching.generatedRow F).2.2) ∧
      ∀ full, accepted ↔ Complexity.Targets.budgetYes F full) := by
  dsimp only
  exact ⟨source_signed_recognition P zero one input T,compileTable_decoded P zero one input T,
    (machine_to_table P zero one input T).2.1⟩

end Grid.Pipeline.Binary
