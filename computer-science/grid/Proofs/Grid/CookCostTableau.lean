import Grid.CookCostTransitions
import Grid.CookCostOutput

/-! Composition of the concrete list scans from source to output.
The charge counts list-cell operations, with index arithmetic still
described by the bounded address operations of the encoder. -/
namespace Grid.Complexity.CookTableau
open Scan (appendCharge eachCharge)

def scanTableau (P : ListedMachine q a) (zero one : Fin a) (input : List Bool) (T : ℕ) :
    Scan (WideCNF (Variables q a (P.instructions.length+a) T
      (band (inputSymbols zero one input).length T))) :=
  let n := (inputSymbols zero one input).length
  let r := P.instructions.length+a
  let B := band n T
  Scan.append
    (Scan.append (scanUniqueness q a r T B) (scanEndpoints P zero one input T))
    (Scan.each T fun i =>
      Scan.append (Scan.each r (scanAction P n T i)) (scanCopy q a r T B i))

@[simp] theorem scanTableau_value (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    (scanTableau P zero one input T).value =
      tableau P.toMachine.padded (inputSymbols zero one input) T := by
  simp [scanTableau,tableau,each]

def tableauCharge (q a r n T : ℕ) : ℕ :=
  let v := r+a
  let B := band n T
  appendCharge (appendCharge (uniquenessCharge q a v T B) (endpointsCharge n T))
    (eachCharge T (appendCharge (eachCharge v (actionCharge r B)) (copyCharge a B)))

theorem scanTableau_total (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    (scanTableau P zero one input T).total ≤ tableauCharge q a P.instructions.length input.length T := by
  have hn : (inputSymbols zero one input).length = input.length := List.length_map _ _
  unfold tableauCharge
  rw [← hn]
  apply Scan.append_total
  · apply Scan.append_total
    · exact scanUniqueness_total ..
    · have hcharge : endpointsCharge (inputSymbols zero one input).length T =
          endpointsCharge input.length T := congrArg (fun n => endpointsCharge n T) hn
      exact hcharge.symm ▸ scanEndpoints_total P zero one input T
  · apply Scan.each_total
    intro i
    exact Scan.append_total (Scan.each_total _ _ _ (fun k => scanAction_total P _ T i k))
      (scanCopy_total _ _ _ _ _ i)

/-- The resulting scan writes the same list of bits as `emit`. -/
def scanComplete (P : ListedMachine q a) (zero one : Fin a) (input : List Bool) (T : ℕ) :
    Scan (List Bool) :=
  let r := P.instructions.length+a
  let n := (inputSymbols zero one input).length
  let B := band n T
  let C := scanTableau P zero one input T
  let numbered := scanNumbering (variableNumber q a r T B) C.value (maxWidth q a r B)
  let bits := scanPayload numbered.value
  ⟨bits.value,C.visits+numbered.visits+bits.visits⟩

@[simp] theorem scanComplete_value (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    (scanComplete P zero one input T).value = (emit P zero one input T).payload := by
  unfold scanComplete emit
  dsimp only
  rw [scanTableau_value,
    scanNumbering_value _ _ _ (fun j => tableau_width _ _ _ _ (List.get_mem _ _ j.isLt))]
  exact scanPayload_value _

def completeCharge (q a r n T : ℕ) : ℕ :=
  let B := band n T
  let W := maxWidth q a (r+a) B
  let N := tableauBound q a (r+a) T B
  let V := baseVariables q a (r+a) T B+N*(W+1)
  tableauCharge q a r n T + outputWork N W V

theorem scanComplete_visits (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    (scanComplete P zero one input T).visits ≤ completeCharge q a P.instructions.length input.length T := by
  unfold scanComplete completeCharge
  dsimp only
  rw [scanTableau_value,Nat.add_assoc]
  have hc := (Scan.visits_le_total (scanTableau P zero one input T)).trans
    (scanTableau_total P zero one input T)
  exact Nat.add_le_add hc (scanOutput_visits P zero one input T)

end Grid.Complexity.CookTableau
