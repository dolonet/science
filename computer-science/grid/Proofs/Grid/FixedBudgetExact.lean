import Grid.FixedBudgetMeaning
import Grid.FixedBudgetTable

/-! The finite table writer agrees byte for byte with the registered
matching-to-budget output. -/
namespace Grid.FixedBudget
open Tripartite MatchCost Pipeline.Binary

theorem rowBit_exact {a : ℕ} (L : List (ThreeMatching.Triple a)) (h : a ≤ L.length)
    (r : Fin (2^(outputWidth (3*a)+2))) :
    rowBit (wire L) r.val = (guardedRowBit (setLists L) r).1 := by
  let y : Evaluation := (wire L,r.val,1)
  have he : (fun j => inputBit y (slotNum (3*a) j)) = fun j => (guardedRowRead r j).1 :=
    funext (guarded_eval L r)
  have hA : allowed y = (bitAllowed (ofNat a) (slots (3*a)) (setLists L) (guardedRowRead r)).1 := by
    rw [bitAllowed_value,show allowed y = _ from allowed_exact L r.val 1,he]
  have hV : isPoint y = (bitPoint (ofNat a) (slots (3*a)) (List.finRange (3*a)) (guardedRowRead r)).1 := by
    rw [bitPoint_value,show isPoint y = _ from point_exact L h r.val 1,he]
  have hP : parity y = (bitParity (slots (3*a)) (guardedRowRead r)).1 := by
    rw [bitParity_value,show parity y = _ from parity_exact L r.val 1,he]
  have hw : coordWidth (wire L) = codeWidth (3*a) := digitClock_len (wire L)
  simp only [rowBit,guardedRowBit,hw,isHole,← hA,← hV,← hP,y,getBit_value,ofNat_value,value_nil]
  rfl

theorem rows_exact {a : ℕ} (L : List (ThreeMatching.Triple a)) (h : a ≤ L.length) :
    rows (wire L) = (mapScan (tableRowMeter ThreeMatching.blockPart (setLists L))
      (List.finRange (2^(outputWidth (3*a)+2)))).1 := by
  have hw : (wire L).1 ≤ (wire L).2.length := by simpa only [wire,wire_length,List.length_map] using h
  have hr : fullRange (wire L) = List.range (2^(outputWidth (3*a)+2)) := fullRange_exact _ hw
  rw [rows,hr,← List.map_coe_finRange,List.map_map,mapScan_value]
  apply congrArg (List.map · (List.finRange (2^(outputWidth (3*a)+2))))
  funext r
  exact (rowBit_exact L h r).trans (guardedRowBit_value _ _)

theorem holes_exact {a : ℕ} (L : List (ThreeMatching.Triple a)) (h : a ≤ L.length) :
    holes (wire L) = (countMeter ThreeMatching.blockPart (setLists L)).1 := by
  have hw : (wire L).1 ≤ (wire L).2.length := by simpa only [wire,wire_length,List.length_map] using h
  have hr : coreRange (wire L) = List.range (2^(6*codeWidth (3*a))) := coreRange_exact _ hw
  rw [← bitHoleCount_value,bitHoleCount,binaryCount_value,countScan_value]
  rw [holes,hr,← List.countP_eq_length_filter,← List.map_coe_finRange,List.countP_map]
  apply congrArg ((List.finRange (2^(6*codeWidth (3*a)))).countP)
  funext r
  exact holeRow_exact L h r

theorem table_exact {a : ℕ} (L : List (ThreeMatching.Triple a)) :
    table (wire L) = (tableMeter ThreeMatching.blockPart (setLists L) a).1 := by
  by_cases h : a ≤ L.length
  · have hw : (wire L).1 ≤ (wire L).2.length := by simpa only [wire,wire_length,List.length_map] using h
    simp only [table,tableMeter,decide_eq_true hw,Bool.true_and,coverMeter_value,covered_exact L h]
    split
    · rw [rows_exact L h,holes_exact L h]
      rfl
    · rfl
  · have hnot : ¬ (wire L).1 ≤ (wire L).2.length := by simpa only [wire,wire_length,List.length_map] using h
    have hc : checkCover (setLists L) = false :=
      Bool.eq_false_of_not_eq_true (fun H => h (coverage_needs_edges L H))
    simp only [table,tableMeter,decide_eq_false hnot,Bool.false_and,Bool.false_eq_true,if_false,coverMeter_value,hc,noCover]

theorem print_exact {a : ℕ} (L : List (ThreeMatching.Triple a)) :
    print (wire L) = printInstance (tableMeter ThreeMatching.blockPart (setLists L) a).1 :=
  congrArg printInstance (table_exact L)

theorem print_bitTable {a : ℕ} (L : List (ThreeMatching.Triple a)) (budget : List Bool)
    (h : value budget = a) :
    print (wire L) = printBitTable (bitTable (setLists L) budget).1 := by
  rw [print_exact,printBitTable_value,bitTable_value,h]

theorem print_matcher (cs : List RawClause) :
    print (wire (accepted (inputFormula cs))) = printInstance (solveMeter cs).1 := by
  rw [print_exact]
  simp only [solveMeter,edgeMeter_value]

end Grid.FixedBudget
