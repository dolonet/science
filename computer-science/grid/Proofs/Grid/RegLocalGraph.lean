import Grid.RegLocalWords

/-! The graph edge callback reads the original input via the
bounded head walk. End markers are handled by the graph registers
before the external input head moves. -/
namespace Grid.RegLocal.Graph
open Grid.LogGraph Grid.LogGraph.Run Grid.LogGraph.Tape
variable {states alphabet : ℕ}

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
    if (readRestored (word w j.val) x).getD false then .one else .zero

theorem inputAt_value (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (i : Fin (x.length+2)) : inputAt M x L i = inputSymbol x.get i := by
  unfold inputAt inputSymbol
  simp only [wordEq_true,Fin.ext_iff,zero, L.inputEnd.property, readRestored_exact]
  split
  · rfl
  · rename_i h
    split
    · rfl
    · rename_i h'
      have hi : i.val-1 < x.length := by have := i.isLt; omega
      generalize hj : sub _ _ _ = j
      have hj' : j.val = i.val-1 := by rw [← hj,sub_value]; rfl
      rw [word_value j.isLt,hj']
      change (if (x.get? (i.val-1)).getD false then _ else _) = _
      rw [List.get?_eq_get (h := hi)]
      rfl

def checkEdge (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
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

theorem checkEdge_value (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (a b : Raw M x.length) : checkEdge M x L a b = rawLocalCheck M x.get a b := by
  simp only [checkEdge,rawLocalCheck,workDigit_correct,inputAt_value,workScan_value,
    L.workSizeWord.property]

def check (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (i j : Fin (vertexCount M x.length)) : Bool :=
  match node M x.length L i, node M x.length L j with
  | some a, some b => checkEdge M x L a b
  | some a, none => decide (a.1 ∈ M.accepting)
  | none, _ => false

theorem check_value (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (i j : Fin (vertexCount M x.length)) : check M x L i j = checkPair M x.get i j := by
  simp only [check,checkPair,node_correct,checkEdge_value]
  cases decodeRaw M x.length i <;> cases decodeRaw M x.length j <;> rfl

end Grid.RegLocal.Graph
