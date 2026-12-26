import Grid.FixedBudgetIncidence

/-! Exact truth-row predicates, including the two parity cells and
the two exterior guards, in the existing numeric order. -/
namespace Grid.FixedBudget
open Tripartite MatchCost Pipeline.Binary

theorem allowed_exact {a : ℕ} (L : List (ThreeMatching.Triple a)) (r o : ℕ) :
    allowed (wire L,r,o) = checkAllowed ThreeMatching.blockPart (setLists L)
      (fun j => inputBit (wire L,r,o) (slotNum (3*a) j)) := by
  unfold allowed checkAllowed
  rw [edgeLists_exact]
  apply any_mapped
  intro S
  unfold inEdge
  have E : vertices (wire L) = 3*a := rfl
  apply slots_all_eq (wire L)
  intro j
  simp only [E]
  congr 1
  apply any_mapped
  intro v
  exact pointBit_exact L v j

theorem point_exact {a : ℕ} (L : List (ThreeMatching.Triple a)) (h : a ≤ L.length) (r o : ℕ) :
    isPoint (wire L,r,o) = checkPoint ThreeMatching.blockPart
      (fun j => inputBit (wire L,r,o) (slotNum (3*a) j)) := by
  have hw : (wire L).1 ≤ (wire L).2.length := by
    change a ≤ (wire L).2.length
    rwa [wire_length]
  unfold isPoint checkPoint
  simp only
  rw [vertexRange_exact _ hw]
  apply any_range_eq (3*a)
  intro v
  apply slots_all_eq (wire L)
  intro j
  exact congrArg (fun b => inputBit (wire L,r,o) (slotNum (3*a) j) == b) (pointBit_exact L v j)

theorem parity_exact {a : ℕ} (L : List (ThreeMatching.Triple a)) (r o : ℕ) :
    parity (wire L,r,o) = checkParity (fun j => inputBit (wire L,r,o) (slotNum (3*a) j)) := by
  unfold parity checkParity
  simp only
  rw [slotRange_exact,← slots_values,← List.countP_eq_length_filter,List.countP_map]
  rfl

theorem holeRow_exact {a : ℕ} (L : List (ThreeMatching.Triple a)) (h : a ≤ L.length)
    (r : Fin (2^(6*codeWidth (3*a)))) :
    hole (wire L,r.val,0) = (bitHoleRow (setLists L) r).1 := by
  unfold hole isHole
  rw [allowed_exact,point_exact L h,bitHoleRow_value]
  simp only [holeMeter,allowedMeter_value,pointMeter_value,inputBit,zero_add,slotNum,Function.comp_def,inputRow]

theorem guarded_eval {a : ℕ} (L : List (ThreeMatching.Triple a))
    (r : Fin (2^(outputWidth (3*a)+2))) (j : Slots (3*a)) :
    inputBit (wire L,r.val,1) (slotNum (3*a) j) = (guardedRowRead r j).1 := by
  rw [guardedRowRead_value]
  change r.val.testBit (1+(slotCode (3*a) j).val) =
    r.val.testBit ((numericIndex (3*a) (.inl j)).val+1)
  exact congrArg r.val.testBit (Nat.add_comm ..)

end Grid.FixedBudget
