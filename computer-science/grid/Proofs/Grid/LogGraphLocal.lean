import Grid.LogGraphResources

/-! Local edge checks on integer labels. No decoded tape or transition
history is needed: each comparison uses a digit of each tape label. -/
namespace Grid.LogGraph
variable {states alphabet n : ℕ}

def readDigit (alphabet : ℕ) : (l : ℕ) → Fin (alphabet^l) → Fin l → Fin alphabet
  | 0, _, i => Fin.elim0 i
  | l+1, t, i =>
    let p : Fin alphabet × Fin (alphabet^l) :=
      finProdFinEquiv.symm (finCongr (pow_succ' alphabet l) t)
    Fin.cases p.1 (readDigit alphabet l p.2) i

theorem readDigit_spec (alphabet l : ℕ) (t : Fin (alphabet^l)) (i : Fin l) :
    readDigit alphabet l t i = (tapeEquiv alphabet l).symm t i := by
  induction l with
  | zero => exact Fin.elim0 i
  | succ l ih =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      change readDigit alphabet l
        ((finProdFinEquiv.symm (finCongr (pow_succ' alphabet l) t)).2) i = _
      rw [ih]
      rfl

abbrev Raw (M : Machine states alphabet) (n : ℕ) :=
  Fin states × Fin (n+2) × Fin (workSize M n) × Fin (alphabet^workSize M n)

def rawEquiv (M : Machine states alphabet) (n : ℕ) : Raw M n ≃ Fin (configCount M n) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans
    finProdFinEquiv)).trans finProdFinEquiv

def decodeRaw (M : Machine states alphabet) (n : ℕ) (a : Fin (vertexCount M n)) :
    Option (Raw M n) := Fin.cases none (fun i => some ((rawEquiv M n).symm i)) a

def decodeTape {M : Machine states alphabet} (a : Raw M n) : Config M n :=
  (a.1,a.2.1,a.2.2.1,(tapeEquiv alphabet (workSize M n)).symm a.2.2.2)

theorem decodeRaw_spec (M : Machine states alphabet) (n : ℕ) (a : Fin (vertexCount M n)) :
    (decodeRaw M n a).map decodeTape = (nodeEquiv M n).symm a := by
  induction a using Fin.cases with
  | zero => rfl
  | succ i => rfl

def RawLocalStep (M : Machine states alphabet) (x : Fin n → Bool) (a b : Raw M n) : Prop :=
  let q := a.1
  let i := a.2.1
  let j := a.2.2.1
  let t := readDigit alphabet (workSize M n) a.2.2.2
  let u := readDigit alphabet (workSize M n) b.2.2.2
  ∃ ins ∈ M.transition q (inputSymbol x i) (t j),
    b.1 = ins.state ∧ headStep ins.inputMove i b.2.1 ∧
      headStep ins.workMove j b.2.2.1 ∧
      (∀ k : Fin (workSize M n), u k = if k = j then ins.write else t k)

instance (M : Machine states alphabet) (x : Fin n → Bool) (a b : Raw M n) :
    Decidable (RawLocalStep M x a b) := by
  unfold RawLocalStep
  infer_instance

private theorem update_iff {α β : Type} [DecidableEq α] (t u : α → β) (j : α) (c : β) :
    (∀ k, u k = if k = j then c else t k) ↔ u = Function.update t j c := by
  simp only [← Function.update_apply]
  exact ⟨fun h => funext h,fun h k => congrFun h k⟩

theorem rawLocal_spec (M : Machine states alphabet) (x : Fin n → Bool) (a b : Raw M n) :
    RawLocalStep M x a b ↔ LocalStep M x (decodeTape a) (decodeTape b) := by
  simp only [RawLocalStep,readDigit_spec,update_iff,LocalStep,decodeTape,
    Config.state,Config.inputHead,Config.workHead,Config.tape]

def rawEdge (M : Machine states alphabet) (x : Fin n → Bool) (a b : Option (Raw M n)) : Prop :=
  match a, b with
  | some a, some b => RawLocalStep M x a b
  | some a, none => a.1 ∈ M.accepting
  | none, _ => False

instance (M : Machine states alphabet) (x : Fin n → Bool) (a b : Option (Raw M n)) :
    Decidable (rawEdge M x a b) := by
  cases a <;> cases b <;> unfold rawEdge <;> infer_instance

theorem rawEdge_unpack (M : Machine states alphabet) (x : Fin n → Bool)
    (a b : Option (Raw M n)) :
    rawEdge M x a b ↔ Edge M x (a.map decodeTape) (b.map decodeTape) := by
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · exact rawLocal_spec M x _ _

/-- A descending counter checks the finite tape positions. -/
def checkCells {bound : ℕ} (test : Fin bound → Bool) : (l : ℕ) → l ≤ bound → Bool
  | 0, _ => true
  | l+1, h => if test ⟨l,h⟩ then checkCells test l (Nat.le_of_lt h) else false

theorem checkCells_true {bound : ℕ} (test : Fin bound → Bool) (l : ℕ) (h : l ≤ bound) :
    checkCells test l h = true ↔ ∀ i : Fin bound, i.val < l → test i = true := by
  induction l with
  | zero => simp [checkCells]
  | succ l ih =>
    rw [checkCells]
    by_cases hz : test ⟨l,h⟩ = true
    · simp only [hz,if_true,ih]
      constructor
      · intro hprev i hi
        by_cases he : i.val = l
        · have hs : i = ⟨l,h⟩ := Fin.ext he
          simpa only [hs] using hz
        · exact hprev i (by omega)
      · intro hall i hi
        exact hall i (Nat.lt_succ_of_lt hi)
    · simp only [hz,if_false,Bool.false_eq_true,false_iff]
      exact fun ha => hz (ha ⟨l,h⟩ (Nat.lt_succ_self _))

def rawLocalCheck (M : Machine states alphabet) (x : Fin n → Bool) (a b : Raw M n) : Bool :=
  let q := a.1
  let i := a.2.1
  let j := a.2.2.1
  let t := readDigit alphabet (workSize M n) a.2.2.2
  let u := readDigit alphabet (workSize M n) b.2.2.2
  decide (∃ ins ∈ M.transition q (inputSymbol x i) (t j),
    b.1 = ins.state ∧ headStep ins.inputMove i b.2.1 ∧
      headStep ins.workMove j b.2.2.1 ∧
      checkCells (fun k => decide (u k = if k = j then ins.write else t k))
        (workSize M n) le_rfl = true)

theorem rawLocalCheck_true (M : Machine states alphabet) (x : Fin n → Bool) (a b : Raw M n) :
    rawLocalCheck M x a b = true ↔ RawLocalStep M x a b := by
  simp only [rawLocalCheck,RawLocalStep,decide_eq_true_eq,checkCells_true,Fin.isLt,true_implies]

def checkPair (M : Machine states alphabet) (x : Fin n → Bool)
    (a b : Fin (vertexCount M n)) : Bool :=
  match decodeRaw M n a, decodeRaw M n b with
  | some a, some b => rawLocalCheck M x a b
  | some a, none => decide (a.1 ∈ M.accepting)
  | none, _ => false

theorem checkPair_eq (M : Machine states alphabet) (x : Fin n → Bool)
    (a b : Fin (vertexCount M n)) : checkPair M x a b = localCheck M x a b := by
  apply Bool.eq_iff_iff.mpr
  rw [localCheck,decide_eq_true_eq,← decodeRaw_spec M n a,← decodeRaw_spec M n b,
    ← rawEdge_unpack]
  unfold checkPair
  cases decodeRaw M n a <;> cases decodeRaw M n b <;>
    simp only [rawEdge,rawLocalCheck_true,decide_eq_true_eq,Bool.false_eq_true]

def emittedGraph (M : Machine states alphabet) (x : Fin n → Bool) :=
  (orderedPairs (vertexCount M n)).filter (fun p => checkPair M x p.1 p.2)

theorem emittedGraph_eq (M : Machine states alphabet) (x : Fin n → Bool) :
    emittedGraph M x = graphRecords M x := by
  simp only [emittedGraph,graphRecords,checkPair_eq]

end Grid.LogGraph
