import Grid.CookCostBitLookup

/-! Address arithmetic used by the tableau and matching stages, with
exact correspondence between binary words and the finite index maps. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau (Scan)

def packProduct (radix x y : List Bool) : Scan (List Bool) :=
  let product := multiply radix x
  let sum := add false y product.value
  ⟨sum.value,product.visits+sum.visits+1⟩

theorem packProduct_value (radix x y : List Bool) :
    value (packProduct radix x y).value = value y+value radix*value x := by
  simp [packProduct,add_value,multiply_value]

theorem packProduct_index {m n : ℕ} (x : Fin m) (y : Fin n) :
    value (packProduct n.bits x.val.bits y.val.bits).value =
      (finProdFinEquiv (x,y)).val := by
  simp [packProduct_value,value_bits]

theorem unpackProduct_index {m n : ℕ} (i : Fin (m*n)) :
    let split := (divide i.val.bits n.bits).value
    value split.quotient = (finProdFinEquiv.symm i).1.val ∧
    value split.remainder = (finProdFinEquiv.symm i).2.val := by
  have h := divide_value i.val.bits n.bits
  simpa only [value_bits,finProdFinEquiv_symm_apply,Fin.divNat,Fin.modNat] using h

def unpackSum (label leftSize : List Bool) : Scan (Bool × List Bool) :=
  let diff := subtract false label leftSize
  if diff.value.borrow then ⟨(false,label),diff.visits+2⟩
  else ⟨(true,diff.value.word),diff.visits+2⟩

theorem unpackSum_value (label leftSize : List Bool) :
    let out := (unpackSum label leftSize).value
    out.1 = decide (value leftSize ≤ value label) ∧
    value out.2 = if value leftSize ≤ value label then value label-value leftSize else value label := by
  unfold unpackSum
  dsimp only
  split
  · have h := (subtract_borrow label leftSize).mp ‹_›
    simp [Nat.not_le_of_lt h]
  · rename_i hn
    have h := Nat.le_of_not_lt (fun hh => hn ((subtract_borrow label leftSize).mpr hh))
    simp [h,subtract_ordinary label leftSize h]

theorem unpackSum_index {m n : ℕ} (i : Fin (m+n)) :
    let result := (unpackSum i.val.bits m.bits).value
    match finSumFinEquiv.symm i with
    | .inl x => result.1 = false ∧ value result.2 = x.val
    | .inr y => result.1 = true ∧ value result.2 = y.val := by
  refine Fin.addCases (fun x => ?_) (fun y => ?_) i
  · simp only [finSumFinEquiv_symm_apply_castAdd]
    have h := unpackSum_value x.val.bits m.bits
    simpa [value_bits,Nat.not_le_of_lt x.isLt] using h
  · simp only [finSumFinEquiv_symm_apply_natAdd]
    have h := unpackSum_value (m+y.val).bits m.bits
    simpa [value_bits] using h

theorem tableBit_index {m : ℕ} (row : Fin (2^m)) (j : Fin m) :
    (getBit row.val.bits j.val.bits).value = Tripartite.inputRow m row j := by
  simp [getBit_value,value_bits,Tripartite.inputRow]

theorem labelBit_index {n : ℕ} (vertex : Fin n) (j : Fin (Tripartite.codeWidth n)) :
    (getBit vertex.val.bits j.val.bits).value = Tripartite.label vertex j := by
  simp [getBit_value,value_bits,Tripartite.label]

/-- Price for one of the arithmetic primitives on two words of at
most the stated length. This does not price opaque functions. -/
def wordPrice (w : ℕ) : ℕ := 64*(w+1)^2

private theorem afford (w coef fixed : ℕ)
    (hc : coef ≤ 64*(w+1)) (hf : fixed ≤ 64*(w+1)) :
    w*coef+fixed ≤ wordPrice w := by
  calc
    _ ≤ w*(64*(w+1))+64*(w+1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hc) hf
    _ = _ := by unfold wordPrice; ring

theorem primitives_bounded (x y : List Bool) {w : ℕ} (hx : x.length ≤ w) (hy : y.length ≤ w) :
    (add false x y).visits ≤ wordPrice w ∧
    (subtract false x y).visits ≤ wordPrice w ∧
    (multiply x y).visits ≤ wordPrice w ∧
    (divide x y).visits ≤ wordPrice w ∧
    (getBit x y).visits ≤ wordPrice w ∧
    (equal x y).visits ≤ wordPrice w := by
  have ha := (add_visits false x y).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 10 (Nat.add_le_add hx hy)) 2)
  have hs := (subtract_visits false x y).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 11 (Nat.add_le_add hx hy)) 1)
  have hm : (multiply x y).visits ≤ w*(20*(w+w)+15)+1 := by
    refine (multiply_visits x y).trans ?_
    gcongr
  have hd : (divide x y).visits ≤ w*(22*(w+w)+6)+2*w+3 := by
    refine (divide_visits x y).trans ?_
    gcongr
  have hg : (getBit x y).visits ≤ 16*(w+1)*(w+1) := by
    refine (getBit_visits x y).trans ?_
    gcongr
  have he := (equal_visits x y).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 22 (Nat.add_le_add hx hy)) 5)
  have hbase : 64*(w+1) ≤ wordPrice w := by
    simpa using afford w 0 (64*(w+1)) (Nat.zero_le _) le_rfl
  refine ⟨ha.trans ((show _ ≤ 64*(w+1) by omega).trans hbase),
    hs.trans ((show _ ≤ 64*(w+1) by omega).trans hbase),hm.trans ?_,hd.trans ?_,
    hg.trans ?_,he.trans ((show _ ≤ 64*(w+1) by omega).trans hbase)⟩
  · exact afford w _ 1 (by omega) (by omega)
  · calc
      _ = w*(22*(w+w)+8)+3 := by ring
      _ ≤ wordPrice w := afford w _ 3 (by omega) (by omega)
  · calc
      _ ≤ 64*(w+1)*(w+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = wordPrice w := by unfold wordPrice; ring

end Grid.Pipeline.Binary
