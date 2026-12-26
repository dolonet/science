import Grid.CookBitMatchingKernel

/-! Repeated point tests, row-bit lookups and budget accumulation in
the matching truth table use binary words. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau MatchCost Tripartite ThreeMatching

def coreRowRead {a : ℕ} (row : Fin (2^(6*codeWidth (3*a)))) (j : Slots (3*a)) :
    Bool × ℕ :=
  let slot := slotWord (ofNat (codeWidth (3*a))) (ofNat j.1.val) (ofNat j.2.1.val) j.2.2
  let bit := getBit (ofNat row.val) slot.value
  (bit.value,slot.visits+bit.visits+1)

private theorem slotCode_val {n : ℕ} (j : Slots n) :
    (slotCode n j).val = (numericIndex n (.inl j)).val := rfl

theorem coreRowRead_value {a : ℕ} (row : Fin (2^(6*codeWidth (3*a)))) (j : Slots (3*a)) :
    (coreRowRead row j).1 = inputRow _ row (slotCode (3*a) j) := by
  simp [coreRowRead,getBit_value,ofNat_value,slotWord_value,inputRow,slotCode_val,numericIndex_left]

def bitHoleRow {a : ℕ} (sets : List (List (Fin (3*a))))
    (row : Fin (2^(6*codeWidth (3*a)))) : Bool × ℕ :=
  let n := 3*a
  let read := coreRowRead row
  let allowed := bitAllowed (ofNat a) (slots n) sets read
  let point := bitPoint (ofNat a) (slots n) (List.finRange n) read
  (allowed.1 && !point.1,allowed.2+point.2+2)

theorem bitHoleRow_value {a : ℕ} (sets : List (List (Fin (3*a))))
    (row : Fin (2^(6*codeWidth (3*a)))) :
    (bitHoleRow sets row).1 = (holeMeter blockPart sets (inputRow _ row ∘ slotCode _)).1 := by
  simp [bitHoleRow,bitAllowed_value,bitPoint_value,coreRowRead_value,holeMeter,allowedMeter_value,
    pointMeter_value,Function.comp_def]

def binaryCount {α : Type} (inspect : α → Bool × ℕ) : List α → Scan (List Bool)
  | [] => ⟨[],1⟩
  | x :: xs =>
    let head := inspect x
    let tail := binaryCount inspect xs
    if head.1 then
      let incr := add true [] tail.value
      ⟨incr.value,head.2+tail.visits+incr.visits+2⟩
    else ⟨tail.value,head.2+tail.visits+2⟩

theorem binaryCount_value {α : Type} (inspect : α → Bool × ℕ) (xs : List α) :
    value (binaryCount inspect xs).value = (countScan inspect xs).1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : (inspect x).1 <;> simp [binaryCount,countScan,h,add_value,ih,Nat.add_comm]

def bitHoleCount {a : ℕ} (sets : List (List (Fin (3*a)))) : Scan (List Bool) :=
  binaryCount (bitHoleRow sets) (List.finRange (2^(6*codeWidth (3*a))))

theorem bitHoleCount_value {a : ℕ} (sets : List (List (Fin (3*a)))) :
    value (bitHoleCount sets).value = (countMeter blockPart sets).1 := by
  unfold bitHoleCount countMeter holeWords
  simp only [binaryCount_value,countScan_value,List.countP_map,bitHoleRow_value,Function.comp_def]

def bitCovered {n : ℕ} (L : List (List (Fin n))) : Bool × ℕ :=
  allScan (fun v => anyScan (fun S => anyScan (fun u =>
    let test := equal (ofNat u.val) (ofNat v.val)
    (test.value,test.visits)) S) L) (List.finRange n)

theorem bitCovered_value {n : ℕ} (L : List (List (Fin n))) :
    (bitCovered L).1 = (coverMeter L).1 := by
  have h (u v : Fin n) : decide (u.val = v.val) = (u == v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,beq_iff_eq,Fin.ext_iff]
  simp only [bitCovered,coverMeter,anyScan_value,allScan_value,equal_value,ofNat_value,h]

def bitTable {a : ℕ} (L : List (List (Fin (3*a)))) (budget : List Bool) :
    (List Bool × ℕ) × ℕ :=
  let c := bitCovered L
  if c.1 then
    let h := bitHoleCount L
    let t := mapScan (guardedRowBit L) (List.finRange (2^(outputWidth (3*a)+2)))
    let k := add false budget h.value
    ((t.1,value k.value),c.2+h.visits+t.2+k.visits+16)
  else (([false,false,false,true],0),c.2+16)

theorem bitTable_value {a : ℕ} (L : List (List (Fin (3*a)))) (budget : List Bool) :
    (bitTable L budget).1 = (tableMeter blockPart L (value budget)).1 := by
  unfold bitTable tableMeter
  simp only [bitCovered_value]
  split
  · simp [mapScan_value,guardedRowBit_value,bitHoleCount_value,add_value]
  · rfl

def solveBitTable (cs : List RawClause) : (List Bool × ℕ) × ℕ :=
  let F := inputFormula cs
  let E := edgeMeter F
  let T := bitTable (setLists E.1) (ofNat (width F))
  (T.1,E.2+T.2+16*(E.1.length+1)+printCharge T.1.1.length T.1.2)

theorem solveBitTable_value (cs : List RawClause) :
    (solveBitTable cs).1 = (solveMeter cs).1 := by
  simp [solveBitTable,solveMeter,bitTable_value]

end Grid.Pipeline.Binary
