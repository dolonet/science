import Grid.CookCostScan

/-! Addressed reads of the two concrete input lists used by the tableau. -/
namespace Grid.Complexity.CookTableau

def scanCommand (P : ListedMachine q a) (k : Fin (P.instructions.length+a)) :
    Scan (Instruction q a) :=
  Fin.addCases
    (fun j => let read := Scan.get P.instructions j
      ⟨read.value,read.visits+1⟩)
    (fun s => ⟨⟨P.accept,s,P.accept,s,.stay⟩,1⟩) k

@[simp] theorem scanCommand_value (P : ListedMachine q a)
    (k : Fin (P.instructions.length+a)) :
    (scanCommand P k).value = P.toMachine.padded.commands k := by
  refine Fin.addCases (fun j => ?_) (fun s => ?_) k
  · simp [scanCommand,ListedMachine.toMachine,Machine.padded]
  · simp [scanCommand,ListedMachine.toMachine,Machine.padded,Fin.addCases_right]

theorem scanCommand_visits (P : ListedMachine q a)
    (k : Fin (P.instructions.length+a)) :
    (scanCommand P k).visits ≤ P.instructions.length+2 := by
  refine Fin.addCases (fun j => ?_) (fun s => ?_) k
  · simp only [scanCommand,Fin.addCases_left]
    exact Nat.add_le_add_right (Scan.get_visits P.instructions j) 1
  · simp [scanCommand,Fin.addCases_right]

def scanSymbol (P : ListedMachine q a) (zero one : Fin a) (input : List Bool) (z : ℤ) :
    Scan (Fin a) :=
  if 0 ≤ z then
    let read := Scan.get? input z.toNat
    ⟨(read.value.map (fun bit => if bit then one else zero)).getD P.blank,read.visits+1⟩
  else ⟨P.blank,1⟩

@[simp] theorem scanSymbol_value (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (z : ℤ) :
    (scanSymbol P zero one input z).value =
      initialTape P.blank (inputSymbols zero one input) z := by
  unfold scanSymbol initialTape
  split
  · simp [inputSymbols,List.get?_map]
  · rfl

theorem scanSymbol_visits (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (z : ℤ) :
    (scanSymbol P zero one input z).visits ≤ input.length+2 := by
  unfold scanSymbol
  split
  · exact Nat.add_le_add_right (Scan.get?_visits input z.toNat) 1
  · simp

end Grid.Complexity.CookTableau
