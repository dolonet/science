import Grid.CookCostUniqueness

/-! Charges for initial/final constraints and the transition clauses.
An instruction is read once per time and instruction-index pair. -/
namespace Grid.Complexity.CookTableau
open Scan (appendCharge eachCharge)

def scanEndpoints (P : ListedMachine q a) (zero one : Fin a) (input : List Bool) (T : ℕ) :
    Scan (WideCNF (Variables q a (P.instructions.length+a) T
      (band (inputSymbols zero one input).length T))) :=
  let n := (inputSymbols zero one input).length
  let c := P.toMachine.padded.boundedInitial (inputSymbols zero one input) T
  Scan.append
    ⟨[[(stateVar 0 c.state,true)],[(headVar 0 c.head,true)],
      [(stateVar (Fin.last T) P.accept,true)]],6⟩
    (Scan.each (band n T) fun p =>
      let sym := scanSymbol P zero one input (address n T p)
      ⟨[[(tapeVar 0 p sym.value,true)]],sym.visits+2⟩)

@[simp] theorem scanEndpoints_value (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    (scanEndpoints P zero one input T).value = endpoints P.toMachine.padded (inputSymbols zero one input) T := by
  simp [scanEndpoints,endpoints,each,Machine.boundedInitial,Machine.padded,ListedMachine.toMachine]

def endpointsCharge (n T : ℕ) : ℕ :=
  appendCharge 9 (eachCharge (band n T) (n+5))

theorem scanEndpoints_total (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    (scanEndpoints P zero one input T).total ≤ endpointsCharge input.length T := by
  have hn : (inputSymbols zero one input).length = input.length := List.length_map _ _
  unfold endpointsCharge
  rw [← hn]
  apply Scan.append_total
  · exact le_rfl
  · apply Scan.each_total
    intro p
    have hh := scanSymbol_visits P zero one input (address (inputSymbols zero one input).length T p)
    simp only [Scan.total,List.length_cons,List.length_nil,hn]
    omega

def scanCopy (q a r T B : ℕ) (i : Fin T) : Scan (WideCNF (Variables q a r T B)) :=
  Scan.each B fun p => Scan.each a fun s =>
    ⟨[[(headVar i.castSucc p,true),(tapeVar i.castSucc p s,false),(tapeVar i.succ p s,true)]],4⟩

@[simp] theorem scanCopy_value (q a r T B : ℕ) (i : Fin T) :
    (scanCopy q a r T B i).value = copyClauses q a r T B i := by
  simp [scanCopy,copyClauses,each]

def copyCharge (a B : ℕ) : ℕ := eachCharge B (eachCharge a 5)

theorem scanCopy_total (q a r T B : ℕ) (i : Fin T) :
    (scanCopy q a r T B i).total ≤ copyCharge a B :=
  Scan.each_total _ _ _ (fun _ => Scan.each_total _ _ _ (fun _ => le_rfl))

def scanFire (u : Instruction q a) (n T : ℕ) (i : Fin T) (k : Fin r)
    (p : Fin (band n T)) : Scan (WideCNF (Variables q a r T (band n T))) :=
  let c := (choiceVar i k,false)
  let h := (headVar i.castSucc p,false)
  ⟨[[c,h,(tapeVar i.castSucc p u.read,true)],[c,h,(tapeVar i.succ p u.write,true)]] ++
    (match movedPosition n T p u.motion with
      | none => [[c,h]]
      | some j => [[c,h,(headVar i.succ j,true)]]),14⟩

@[simp] theorem scanFire_value (M : Machine q a r) (n T : ℕ) (i : Fin T) (k : Fin r)
    (p : Fin (band n T)) :
    (scanFire (M.commands k) n T i k p).value = firesAt M n T i k p := rfl

theorem scanFire_total (u : Instruction q a) (n T : ℕ) (i : Fin T) (k : Fin r)
    (p : Fin (band n T)) :
    (scanFire u n T i k p).total ≤ 17 := by
  simp only [scanFire,Scan.total,List.length_append,List.length_cons,List.length_nil]
  split <;> simp

def scanAction (P : ListedMachine q a) (n T : ℕ) (i : Fin T)
    (k : Fin (P.instructions.length+a)) :
    Scan (WideCNF (Variables q a (P.instructions.length+a) T (band n T))) :=
  let command := scanCommand P k
  let u := command.value
  let c := (choiceVar i k,false)
  let rows := Scan.append
    ⟨[[c,(stateVar i.castSucc u.source,true)],[c,(stateVar i.succ u.target,true)]],6⟩
    (Scan.each (band n T) (scanFire u n T i k))
  ⟨rows.value,command.visits+rows.visits⟩

@[simp] theorem scanAction_value (P : ListedMachine q a) (n T : ℕ) (i : Fin T)
    (k : Fin (P.instructions.length+a)) :
    (scanAction P n T i k).value = actionClauses P.toMachine.padded n T i k := by
  simp [scanAction,actionClauses,each]

def actionCharge (r B : ℕ) : ℕ :=
  r+2 + appendCharge 8 (eachCharge B 17)

theorem scanAction_total (P : ListedMachine q a) (n T : ℕ) (i : Fin T)
    (k : Fin (P.instructions.length+a)) :
    (scanAction P n T i k).total ≤ actionCharge P.instructions.length (band n T) := by
  let command := scanCommand P k
  let u := command.value
  let c := (@choiceVar q a (P.instructions.length+a) T (band n T) i k,false)
  let rows := Scan.append
    ⟨[[c,(stateVar i.castSucc u.source,true)],[c,(stateVar i.succ u.target,true)]],6⟩
    (Scan.each (band n T) (scanFire u n T i k))
  have hr : rows.total ≤ appendCharge 8 (eachCharge (band n T) 17) :=
    Scan.append_total le_rfl (Scan.each_total _ _ _ (fun p => scanFire_total u n T i k p))
  have hc := scanCommand_visits P k
  change command.visits+rows.visits+rows.value.length ≤ _
  rw [Nat.add_assoc]
  exact Nat.add_le_add hc hr

end Grid.Complexity.CookTableau
