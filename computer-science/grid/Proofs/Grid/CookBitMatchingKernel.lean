import Grid.CookBitTargets

/-! The matching table's repeated point and incidence scans with the
actual row and vertex bit operations. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau MatchCost Tripartite ThreeMatching

def bitPoint (side : List Bool) {n : ℕ} (keys : List (Slots n))
    (vertices : List (Fin n)) (read : Slots n → Bool × ℕ) : Bool × ℕ :=
  anyScan (fun v => allScan (fun j =>
    let x := read j
    let p := blockPointBits side (ofNat v.val) (ofNat j.1.val) (ofNat j.2.1.val) j.2.2
    (x.1 == p.value,x.2+p.visits+1)) keys) vertices

def bitAllowed (side : List Bool) {n : ℕ} (keys : List (Slots n))
    (sets : List (List (Fin n))) (read : Slots n → Bool × ℕ) : Bool × ℕ :=
  anyScan (fun S => allScan (fun j =>
    let x := read j
    let t := anyScan (fun v =>
      let p := blockPointBits side (ofNat v.val) (ofNat j.1.val) (ofNat j.2.1.val) j.2.2
      (p.value,p.visits)) S
    (!(x.1) || t.1,x.2+t.2+3)) keys) sets

private theorem point_code {a : ℕ} (v : Fin (3*a)) (j : Slots (3*a)) :
    (blockPointBits (ofNat a) (ofNat v.val) (ofNat j.1.val) (ofNat j.2.1.val) j.2.2).value =
      blockPoint blockPart v j := by
  simpa only [blockPointBits_value,ofNat_value,value_bits] using blockPointBits_index (a:=a) v j

theorem bitPoint_value {a : ℕ} (read : Slots (3*a) → Bool × ℕ) :
    (bitPoint (ofNat a) (slots (3*a)) (List.finRange (3*a)) read).1 =
      checkPoint blockPart (fun j => (read j).1) := by
  simp only [bitPoint,anyScan_value,allScan_value,point_code,checkPoint]

theorem bitAllowed_value {a : ℕ} (sets : List (List (Fin (3*a))))
    (read : Slots (3*a) → Bool × ℕ) :
    (bitAllowed (ofNat a) (slots (3*a)) sets read).1 =
      checkAllowed blockPart sets (fun j => (read j).1) := by
  simp only [bitAllowed,anyScan_value,allScan_value,point_code,checkAllowed]

def bitParity {n : ℕ} (keys : List (Slots n)) (read : Slots n → Bool × ℕ) : Bool × ℕ :=
  let step := countScan read keys
  (decide (step.1%2 = 1),step.2+1)

theorem bitParity_value {n : ℕ} (read : Slots n → Bool × ℕ) :
    (bitParity (slots n) read).1 = checkParity (fun j => (read j).1) := by
  simp [bitParity,checkParity,countScan_value]

theorem bitPoint_bound {n : ℕ} (side : List Bool) (keys : List (Slots n))
    (vertices : List (Fin n)) (read : Slots n → Bool × ℕ) {R P : ℕ}
    (hr : ∀ j ∈ keys, (read j).2 ≤ R)
    (hp : ∀ v ∈ vertices, ∀ j ∈ keys,
      (blockPointBits side (ofNat v.val) (ofNat j.1.val) (ofNat j.2.1.val) j.2.2).visits ≤ P) :
    (bitPoint side keys vertices read).2 ≤ ((R+P+2)*keys.length+2)*vertices.length+1 := by
  unfold bitPoint
  refine (anyScan_bound _ _ (K:=(R+P+2)*keys.length+1) ?_).trans_eq (by ring)
  intro v hv
  apply allScan_bound _ _ (K:=R+P+1)
  intro j hj
  have ha := hr j hj
  have hb := hp v hv j hj
  dsimp only
  omega

theorem bitAllowed_bound {n : ℕ} (side : List Bool) (keys : List (Slots n))
    (sets : List (List (Fin n))) (read : Slots n → Bool × ℕ) {R P : ℕ}
    (hl : ∀ S ∈ sets, S.length ≤ 3) (hr : ∀ j ∈ keys, (read j).2 ≤ R)
    (hp : ∀ S ∈ sets, ∀ v ∈ S, ∀ j ∈ keys,
      (blockPointBits side (ofNat v.val) (ofNat j.1.val) (ofNat j.2.1.val) j.2.2).visits ≤ P) :
    (bitAllowed side keys sets read).2 ≤ ((R+3*P+8)*keys.length+2)*sets.length+1 := by
  unfold bitAllowed
  refine (anyScan_bound _ _ (K:=(R+3*P+8)*keys.length+1) ?_).trans_eq (by ring)
  intro S hs
  apply allScan_bound _ _ (K:=R+3*P+7)
  intro j hj
  have ha := hr j hj
  have hb := anyScan_bound
    (fun v : Fin n =>
      let p := blockPointBits side (ofNat v.val) (ofNat j.1.val) (ofNat j.2.1.val) j.2.2
      (p.value,p.visits)) S (K:=P) (fun v hv => hp S hs v hv j hj)
  have hc := Nat.mul_le_mul_right (P+1) (hl S hs)
  dsimp only at hb ⊢
  rw [Nat.mul_comm (P+1) S.length] at hb
  omega

def guardedRowRead {a : ℕ} (row : Fin (2^(outputWidth (3*a)+2))) (j : Slots (3*a)) :
    Bool × ℕ :=
  let read := innerSlotBit (ofNat row.val) (ofNat (codeWidth (3*a))) (ofNat j.1.val)
    (ofNat j.2.1.val) j.2.2
  (read.value,read.visits)

theorem guardedRowRead_value {a : ℕ} (row : Fin (2^(outputWidth (3*a)+2))) (j : Slots (3*a)) :
    (guardedRowRead row j).1 =
      Complexity.inside (inputRow _ row) (numericIndex (3*a) (.inl j)) := by
  simp [guardedRowRead,innerSlotBit_value,numericIndex_left,Complexity.inside,inputRow]

def guardedRowBit {a : ℕ} (sets : List (List (Fin (3*a))))
    (row : Fin (2^(outputWidth (3*a)+2))) : Bool × ℕ :=
  let n := 3*a
  let word := ofNat row.val
  let read := guardedRowRead row
  let left := getBit word []
  let right := getBit word (ofNat (outputWidth n+1))
  let p := getBit word (ofNat (6*codeWidth n+1))
  let q := getBit word (ofNat (6*codeWidth n+2))
  let allowed := bitAllowed (ofNat a) (slots n) sets read
  let point := bitPoint (ofNat a) (slots n) (List.finRange n) read
  let parity := bitParity (slots n) read
  (left.value && right.value &&
    ((allowed.1 && p.value && q.value) ||
     (allowed.1 && !point.1 && (p.value == parity.1) && (q.value == !parity.1))),
    left.visits+right.visits+p.visits+q.visits+allowed.2+point.2+parity.2+12)

private theorem guardIndex {n : ℕ} (b : Bool) :
    (numericIndex n (.inr b)).val = 6*codeWidth n+b.toNat := by
  cases b <;> simp [numericIndex,finSumFinEquiv,Fin.natAdd,finTwoEquiv,Nat.mul_assoc,
    Nat.mul_left_comm,Nat.mul_comm] <;> ring

theorem guardedRowBit_value {a : ℕ} (sets : List (List (Fin (3*a))))
    (row : Fin (2^(outputWidth (3*a)+2))) :
    (guardedRowBit sets row).1 = (tableRowMeter blockPart sets row).1 := by
  simp only [guardedRowBit,bitPoint_value,bitAllowed_value,bitParity_value,guardedRowRead_value,
    getBit_value,ofNat_value,value_nil,tableRowMeter,bitMeter,allowedMeter_value,holeMeter,
    pointMeter_value,parityMeter_value,Tripartite.inside,Function.comp_def,Complexity.inside,inputRow,
    Fin.val_succ,Fin.castSucc,Fin.castAdd,Fin.castLE,Fin.val_last]
  rw [guardIndex (n:=3*a) false,guardIndex (n:=3*a) true]
  rfl

end Grid.Pipeline.Binary
