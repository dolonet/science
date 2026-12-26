import Grid.CookCostPointBits

/-! Binary address construction for the slots in the actual table
writer. The outer guard uses a one-position offset. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau (Scan)

def slotWord (width block coordinate : List Bool) (polarity : Bool) : Scan (List Bool) :=
  let pairWord := packProduct [false,true] coordinate [polarity]
  let slot := packProduct (false :: width) block pairWord.value
  ⟨slot.value,pairWord.visits+slot.visits+2⟩

theorem slotWord_value (width block coordinate : List Bool) (polarity : Bool) :
    value (slotWord width block coordinate polarity).value =
      polarity.toNat+2*value coordinate+(2*value width)*value block := by
  simp [slotWord,packProduct_value]

def innerSlotBit (row width block coordinate : List Bool) (polarity : Bool) : Scan Bool :=
  let slot := slotWord width block coordinate polarity
  let offset := add true [] slot.value
  let result := getBit row offset.value
  ⟨result.value,slot.visits+offset.visits+result.visits+1⟩

theorem innerSlotBit_value (row width block coordinate : List Bool) (polarity : Bool) :
    (innerSlotBit row width block coordinate polarity).value = (value row).testBit
      (polarity.toNat+2*value coordinate+(2*value width)*value block+1) := by
  simp [innerSlotBit,getBit_value,add_value,slotWord_value]

theorem numericIndex_left {n : ℕ} (j : Tripartite.Slots n) :
    (Tripartite.numericIndex n (.inl j)).val =
      j.2.2.toNat+2*j.2.1.val+(2*Tripartite.codeWidth n)*j.1.val := by
  rcases j with ⟨block,coordinate,polarity⟩
  cases polarity <;>
    change _ = _ <;>
    simp [Tripartite.numericIndex,finTwoEquiv,finProdFinEquiv,Fin.castAdd,Fin.castLE,Nat.mul_comm]

theorem innerSlotBit_index {n m : ℕ} (hw : m = Tripartite.outputWidth n)
    (row : Fin (2^(m+2))) (j : Tripartite.Slots n) :
    (innerSlotBit row.val.bits (Tripartite.codeWidth n).bits j.1.val.bits
      j.2.1.val.bits j.2.2).value =
      Complexity.inside (Tripartite.inputRow (m+2) row)
        (Fin.cast hw.symm (Tripartite.numericIndex n (.inl j))) := by
  subst m
  simp [innerSlotBit_value,numericIndex_left,value_bits,Complexity.inside,Tripartite.inputRow]

theorem packProduct_length (radix x y : List Bool) :
    (packProduct radix x y).value.length ≤ 2*radix.length+x.length+y.length+2 := by
  have hm := multiply_length radix x
  have ha := add_length false y (multiply radix x).value
  unfold packProduct
  dsimp only
  omega

theorem packProduct_visits (radix x y : List Bool) {w : ℕ}
    (hr : radix.length ≤ w) (hx : x.length ≤ w) (hy : y.length ≤ w) :
    (packProduct radix x y).visits ≤ wordPrice w+40*w+13 := by
  have hm := (primitives_bounded radix x hr hx).2.2.1
  have hl := multiply_length radix x
  have ha := add_visits false y (multiply radix x).value
  unfold packProduct
  dsimp only
  omega

def slotBitPrice (w : ℕ) : ℕ :=
  let u := 4*w+12
  4*wordPrice u+80*u+29

theorem innerSlotBit_visits (row width block coordinate : List Bool) (polarity : Bool)
    {w : ℕ} (hr : row.length ≤ w) (hw : width.length ≤ w)
    (hb : block.length ≤ w) (hc : coordinate.length ≤ w) :
    (innerSlotBit row width block coordinate polarity).visits ≤ slotBitPrice w := by
  let pairWord := packProduct [false,true] coordinate [polarity]
  let slot := packProduct (false :: width) block pairWord.value
  let offset := add true [] slot.value
  let u := 4*w+12
  have hp : pairWord.value.length ≤ w+7 :=
    (packProduct_length _ _ _).trans (by simp only [List.length_cons,List.length_nil]; omega)
  have hs : slot.value.length ≤ 4*w+11 :=
    (packProduct_length _ _ _).trans (by simp only [List.length_cons]; omega)
  have ho : offset.value.length ≤ u := (add_length true [] slot.value).trans
    (by simp only [List.length_nil,Nat.zero_max,u]; omega)
  have h₁ := packProduct_visits [false,true] coordinate [polarity] (w:=u)
    (by simp [u]) (by dsimp only [u]; omega) (by simp [u])
  have h₂ := packProduct_visits (false :: width) block pairWord.value (w:=u)
    (by simp only [List.length_cons,u]; omega) (by dsimp only [u]; omega) (by dsimp only [u]; omega)
  have ha : offset.visits ≤ wordPrice u := by
    have hh := add_visits true [] slot.value
    have ht : 10*(0+slot.value.length)+2 ≤ 64*(u+1) := by dsimp only [u]; omega
    have hcap : 64*(u+1) ≤ wordPrice u := by
      unfold wordPrice
      calc
        _ ≤ 64*(u+1)*(u+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        _ = _ := by ring
    exact hh.trans (ht.trans hcap)
  have hg := (primitives_bounded row offset.value (show row.length ≤ u by
    dsimp only [u]; omega) ho).2.2.2.2.1
  change pairWord.visits+slot.visits+2+offset.visits+
    (getBit row offset.value).visits+1 ≤ 4*wordPrice u+80*u+29
  change pairWord.visits ≤ _ at h₁
  change slot.visits ≤ _ at h₂
  omega

end Grid.Pipeline.Binary
