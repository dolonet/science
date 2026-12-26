import Grid.CookCostLists

/-! Charges for the one-hot part of the actual bounded tableau. -/
namespace Grid.Complexity.CookTableau
open Scan (appendCharge eachCharge)

def scanOneHot {k : ℕ} (variableAt : Fin k → α) : Scan (WideCNF α) :=
  Scan.append ⟨[(List.finRange k).map (fun i => (variableAt i,true))],2*k+3⟩
    (Scan.each k (fun i => Scan.each k (fun j =>
      if i = j then ⟨[],1⟩ else ⟨[[(variableAt i,false),(variableAt j,false)]],4⟩)))

@[simp] theorem scanOneHot_value {k : ℕ} (variableAt : Fin k → α) :
    (scanOneHot variableAt).value = oneHot variableAt := by
  simp only [scanOneHot,Scan.append_value,Scan.each_value,oneHot,each]
  congr 1
  apply congrArg ((List.finRange k).bind)
  funext i
  apply congrArg ((List.finRange k).bind)
  funext j
  split <;> rfl

def oneHotCharge (k : ℕ) : ℕ :=
  appendCharge (2*k+4) (eachCharge k (eachCharge k 5))

theorem scanOneHot_total {k : ℕ} (variableAt : Fin k → α) :
    (scanOneHot variableAt).total ≤ oneHotCharge k := by
  apply Scan.append_total
  · simp [Scan.total]
  · apply Scan.each_total
    intro i
    apply Scan.each_total
    intro j
    split <;> simp [Scan.total]

def scanUniqueness (q a r T B : ℕ) : Scan (WideCNF (Variables q a r T B)) :=
  Scan.append
    (Scan.each (T+1) (fun i => Scan.append (Scan.append
      (scanOneHot (@stateVar q a r T B i)) (scanOneHot (@headVar q a r T B i)))
      (Scan.each B (fun p => scanOneHot (@tapeVar q a r T B i p)))))
    (Scan.each T (fun i => scanOneHot (@choiceVar q a r T B i)))

@[simp] theorem scanUniqueness_value (q a r T B : ℕ) :
    (scanUniqueness q a r T B).value = uniqueness q a r T B := by
  simp [scanUniqueness,uniqueness,each]

def uniquenessCharge (q a r T B : ℕ) : ℕ :=
  appendCharge
    (eachCharge (T+1) (appendCharge (appendCharge (oneHotCharge q) (oneHotCharge B))
      (eachCharge B (oneHotCharge a))))
    (eachCharge T (oneHotCharge r))

theorem scanUniqueness_total (q a r T B : ℕ) :
    (scanUniqueness q a r T B).total ≤ uniquenessCharge q a r T B := by
  apply Scan.append_total
  · apply Scan.each_total
    intro i
    apply Scan.append_total
    · exact Scan.append_total (scanOneHot_total _) (scanOneHot_total _)
    · exact Scan.each_total _ _ _ (fun _ => scanOneHot_total _)
  · exact Scan.each_total _ _ _ (fun _ => scanOneHot_total _)

end Grid.Complexity.CookTableau
