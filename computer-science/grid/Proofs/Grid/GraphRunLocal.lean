import Grid.GraphRunDecode

/-! Local edge recognition in the graph writer. The remaining input
suffix models the read-only head. The instruction table belongs to
the fixed source machine. -/
namespace Grid.LogGraph.Run
open Tape
variable {states alphabet : ℕ}

def seek {w : ℕ} : (offset : ℕ) → offset < 2^w → List Bool → Bool
  | _, _, [] => false
  | 0, _, b::_ => b
  | k+1, h, _::bs => seek k ((Nat.lt_succ_self _).trans h) bs

theorem seek_value {w k : ℕ} (h : k < 2^w) (x : List Bool) :
    seek k h x = inputBit x k := by
  induction x generalizing k with
  | nil => cases k <;> rfl
  | cons b x ih => cases k with
    | zero => rfl
    | succ k => exact ih _

def inputAt (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (i : Fin (x.length+2)) : InputSymbol :=
  let w := wordBits M x.length
  let a : Word w := ⟨i.val,i.isLt.trans (scalar_fit M x.length _ (by simp))⟩
  if left : wordEq a (zero w) = true then .left
  else if wordEq a L.inputEnd.val = true then .right
  else
    let j := sub a (one (width_pos M x.length)) (by
      have hn : i.val ≠ 0 := by
        intro h
        exact left ((wordEq_true ..).mpr (Fin.ext h))
      change 1 ≤ i.val
      omega)
    if seek j.val j.isLt x then .one else .zero

theorem inputAt_value (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (i : Fin (x.length+2)) : inputAt M x L i = inputSymbol x.get i := by
  unfold inputAt inputSymbol
  simp only [wordEq_true,Fin.ext_iff,zero, L.inputEnd.property,seek_value,sub_value]
  split
  · rfl
  · rename_i h
    split
    · rfl
    · rename_i h'
      have hi : i.val-1 < x.length := by have := i.isLt; omega
      change (if inputBit x (i.val-1) then _ else _) = _
      rw [inputBit_eq x ⟨i.val-1,hi⟩]

def workScan {w m : ℕ} (test : Fin m → Bool) : (j : ℕ) → j ≤ m → j < 2^w → Bool
  | 0, _, _ => true
  | j+1, hm, hw =>
    if test ⟨j,hm⟩ then workScan test j (Nat.le_of_lt hm) ((Nat.lt_succ_self _).trans hw)
    else false

theorem workScan_value {w m : ℕ} (test : Fin m → Bool) (j : ℕ) (hm : j ≤ m) (hw : j < 2^w) :
    workScan test j hm hw = checkCells test j hm := by
  induction j with
  | zero => rfl
  | succ j ih => rw [workScan,checkCells]; split <;> first | rfl | exact ih _ _

def testEdge (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (a b : Raw M x.length) : Bool :=
  let n := x.length
  let w := wordBits M n
  let q := a.1
  let i := a.2.1
  let j := a.2.2.1
  let t := workDigit M n L a.2.2.2
  let u := workDigit M n L b.2.2.2
  let count := L.workSizeWord.val
  decide (∃ ins ∈ M.transition q (inputAt M x L i) (t j),
    b.1 = ins.state ∧ headStep ins.inputMove i b.2.1 ∧
      headStep ins.workMove j b.2.2.1 ∧
      workScan (w:=w) (fun k => decide (u k = if k = j then ins.write else t k))
        count.val L.workSizeWord.property.le count.isLt = true)

theorem local_value (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (a b : Raw M x.length) : testEdge M x L a b = rawLocalCheck M x.get a b := by
  simp only [testEdge,rawLocalCheck,workDigit_correct,inputAt_value,workScan_value,
    L.workSizeWord.property]

def check (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (i j : Fin (vertexCount M x.length)) : Bool :=
  match node M x.length L i, node M x.length L j with
  | some a, some b => testEdge M x L a b
  | some a, none => decide (a.1 ∈ M.accepting)
  | none, _ => false

theorem check_value (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (i j : Fin (vertexCount M x.length)) : check M x L i j = checkPair M x.get i j := by
  simp only [check,checkPair,node_correct,local_value]
  cases decodeRaw M x.length i <;> cases decodeRaw M x.length j <;> rfl

end Grid.LogGraph.Run
