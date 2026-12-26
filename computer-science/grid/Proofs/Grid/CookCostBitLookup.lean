import Grid.CookCostBitFormat

/-! Indexed bit reads with a binary offset and no unit-cost integer
decrement. Cost grows with the lengths of both input words. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau (Scan)

def getBit : List Bool → List Bool → Scan Bool
  | [], _ => ⟨false,1⟩
  | b :: bs, index =>
    let nz := nonzero index
    if nz.value then
      let smaller := subtract false index [true]
      let next := getBit bs smaller.value.word
      ⟨next.value,nz.visits+smaller.visits+next.visits+3⟩
    else ⟨b,nz.visits+2⟩

theorem getBit_value (word index : List Bool) :
    (getBit word index).value = (value word).testBit (value index) := by
  induction word generalizing index with
  | nil => simp [getBit]
  | cons b bs ih =>
    rw [getBit]
    dsimp only
    split
    · rename_i h
      rw [ih,subtract_ordinary index [true] (by
        have := (nonzero_value index).mp h
        change 1 ≤ value index
        omega)]
      have hp := (nonzero_value index).mp h
      have he : value index = (value index-1).succ := by omega
      change (value bs).testBit (value index-1) = _
      have ht : value bs = value (b :: bs)/2 := tail_value (b :: bs)
      rw [ht,← Nat.testBit_succ,← he]
    · rename_i h
      have he : value index = 0 := Nat.eq_zero_of_not_pos
        (fun hh => h ((nonzero_value index).mpr hh))
      rw [he,Nat.testBit_zero]
      exact head_value (b :: bs)

theorem getBit_visits (word index : List Bool) :
    (getBit word index).visits ≤ 16*(word.length+1)*(index.length+1) := by
  induction word generalizing index with
  | nil =>
    simp only [getBit,List.length_nil,Nat.zero_add,Nat.mul_one]
    omega
  | cons b bs ih =>
    rw [getBit]
    dsimp only
    have hz := nonzero_visits index
    split
    · rename_i h
      have hlen : 1 ≤ index.length := by
        cases index with
        | nil => simp [nonzero] at h
        | cons a xs => simp
      have hsub := subtract_visits false index [true]
      have hsize := subtract_length false index [true]
      simp only [List.length_cons,List.length_nil,zero_add,max_eq_left hlen] at hsub hsize
      have hp := ih (subtract false index [true]).value.word
      rw [hsize] at hp
      dsimp only
      calc
        _ ≤ 16*(bs.length+1)*(index.length+1)+16*(index.length+1) := by omega
        _ = _ := by simp only [List.length_cons,Nat.succ_eq_add_one]; ring
    · dsimp only
      have ht : 4*(index.length+1) ≤ 16*((b :: bs).length+1)*(index.length+1) := by
        apply Nat.mul_le_mul_right
        exact (by decide : 4 ≤ 16).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      omega

def equal (x y : List Bool) : Scan Bool :=
  let ab := subtract false x y
  let ba := subtract false y x
  ⟨!ab.value.borrow && !ba.value.borrow,ab.visits+ba.visits+3⟩

private theorem not_true (b : Bool) : (!b) = true ↔ b ≠ true := by
  cases b <;> decide

theorem equal_value (x y : List Bool) : (equal x y).value = decide (value x = value y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [equal,Bool.and_eq_true,not_true,Ne,subtract_borrow,decide_eq_true_eq]
  omega

theorem equal_visits (x y : List Bool) : (equal x y).visits ≤ 22*(x.length+y.length)+5 := by
  have ha := subtract_visits false x y
  have hb := subtract_visits false y x
  unfold equal
  dsimp only
  omega

end Grid.Pipeline.Binary
