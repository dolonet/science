import Grid.GraphTapeArithmetic

/-! A one-pair decoder and checker using the binary word routines. On
the read-only word the current suffix denotes head position. -/
namespace Grid.LogGraph.Tape
open Complexity.Stream
variable {states alphabet : ℕ}

private theorem radix_pos {u v : ℕ} (a : Fin (u*v)) : 0 < v := by
  by_contra h
  have hv : v = 0 := by omega
  have ha := a.isLt
  simp [hv] at ha

def splitCode {u v : ℕ} (a : Fin (u*v)) : Fin u × Fin v :=
  let p := divide a.val v
  (⟨p.1,by
    change (divide a.val v).1 < u
    rw [divide_spec a.val v (radix_pos a)]
    exact (finProdFinEquiv.symm a).1.isLt⟩,
   ⟨p.2,by
    change (divide a.val v).2 < v
    rw [divide_spec a.val v (radix_pos a)]
    exact Nat.mod_lt _ (radix_pos a)⟩)

theorem splitCode_eq {u v : ℕ} (a : Fin (u*v)) :
    splitCode a = finProdFinEquiv.symm a := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [splitCode,divide_spec _ _ (radix_pos a)] <;> rfl

def splitConfiguration (M : Machine states alphabet) (n : ℕ) (i : Fin (configCount M n)) :
    Raw M n :=
  let a := splitCode (u:=states) (v:=(n+2)*(workSize M n*alphabet^workSize M n)) i
  let b := splitCode a.2
  let c := splitCode b.2
  (a.1,b.1,c.1,c.2)

theorem splitConfiguration_eq (M : Machine states alphabet) (n : ℕ) (i : Fin (configCount M n)) :
    splitConfiguration M n i = (rawEquiv M n).symm i := by
  simp only [splitConfiguration,splitCode_eq]
  rfl

def splitNode (M : Machine states alphabet) (n : ℕ) (i : Fin (vertexCount M n)) :
    Option (Raw M n) := Fin.cases none (some ∘ splitConfiguration M n) i

theorem splitNode_eq (M : Machine states alphabet) (n : ℕ) (i : Fin (vertexCount M n)) :
    splitNode M n i = decodeRaw M n i := by
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    change some (splitConfiguration M n i) = some ((rawEquiv M n).symm i)
    rw [splitConfiguration_eq]

def digit (alphabet : ℕ) : (l : ℕ) → Fin (alphabet^l) → Fin l → Fin alphabet
  | 0, _, i => Fin.elim0 i
  | l+1, t, i =>
    let p : Fin alphabet × Fin (alphabet^l) := splitCode (finCongr (pow_succ' alphabet l) t)
    Fin.cases p.1 (digit alphabet l p.2) i

theorem digit_eq (alphabet l : ℕ) (t : Fin (alphabet^l)) (i : Fin l) :
    digit alphabet l t i = readDigit alphabet l t i := by
  induction l with
  | zero => exact Fin.elim0 i
  | succ l ih =>
    cases i using Fin.cases with
    | zero => simp [digit,readDigit,splitCode_eq]
    | succ i => simp [digit,readDigit,splitCode_eq,ih]

def inputBit : List Bool → ℕ → Bool
  | [], _ => false
  | b::_, 0 => b
  | _::bs, j+1 => inputBit bs j

theorem inputBit_eq (x : List Bool) (j : Fin x.length) : inputBit x j.val = x.get j := by
  induction x with
  | nil => exact Fin.elim0 j
  | cons b x ih =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact ih j

private def checkLocalBinary (M : Machine states alphabet) (x : List Bool)
    (a b : Raw M x.length) : Bool :=
  let q := a.1
  let i := a.2.1
  let j := a.2.2.1
  let t := digit alphabet (workSize M x.length) a.2.2.2
  let u := digit alphabet (workSize M x.length) b.2.2.2
  decide (∃ ins ∈ M.transition q (inputSymbol (fun k => inputBit x k.val) i) (t j),
    b.1 = ins.state ∧ headStep ins.inputMove i b.2.1 ∧
      headStep ins.workMove j b.2.2.1 ∧
      checkCells (fun k => decide (u k = if k = j then ins.write else t k))
        (workSize M x.length) le_rfl = true)

theorem checkLocalBinary_eq (M : Machine states alphabet) (x : List Bool)
    (a b : Raw M x.length) : checkLocalBinary M x a b = rawLocalCheck M x.get a b := by
  simp only [checkLocalBinary,rawLocalCheck,digit_eq,inputBit_eq]

def checkBinary (M : Machine states alphabet) (x : List Bool)
    (a b : Fin (vertexCount M x.length)) : Bool :=
  match splitNode M x.length a, splitNode M x.length b with
  | some a, some b => checkLocalBinary M x a b
  | some a, none => decide (a.1 ∈ M.accepting)
  | none, _ => false

theorem checkBinary_eq (M : Machine states alphabet) (x : List Bool)
    (a b : Fin (vertexCount M x.length)) : checkBinary M x a b = checkPair M x.get a b := by
  unfold checkBinary checkPair
  rw [splitNode_eq,splitNode_eq]
  cases decodeRaw M x.length a <;> cases decodeRaw M x.length b <;> simp [checkLocalBinary_eq]

def nextBinaryRecord (M : Machine states alphabet) (x : List Bool)
    (a b : Fin (vertexCount M x.length)) : Option Record :=
  if checkBinary M x a b then some (.graph,load (vertexCount M x.length) 0 0 a.val b.val 0)
  else none

theorem nextBinaryRecord_eq (M : Machine states alphabet) (x : List Bool)
    (a b : Fin (vertexCount M x.length)) : nextBinaryRecord M x a b = nextRecord M x.get a b := by
  rw [nextBinaryRecord,checkBinary_eq,nextRecord]

end Grid.LogGraph.Tape
