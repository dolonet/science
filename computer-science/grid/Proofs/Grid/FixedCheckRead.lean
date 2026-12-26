import Grid.FixedCheckRule

/-! Address arithmetic and loop domains agree with the serialized
record verifier, including a zero record count. -/
namespace Grid.FixedCheck
open FiniteProgram BudgetVerify
open FiniteProgram.Realized
variable {α : Type} [Data α]

open Verifier Verifier.Loop Verifier.Gate
variable {n N : ℕ}
variable (b : Box) (e : Evidence (volume b.h) (2^volume b.h))

def load (b : Box) (bits : List Bool) : Input := (b.sides,b.budget,b.rows,bits)
def view (b : Box) (e : Evidence (volume b.h) (2^volume b.h)) := load b e.bits

theorem bounded_eq (l : List Bool) (n : ℕ) (h : n ≤ l.length) :
    bounded l n = List.range n := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  unfold bounded
  rw [hk,List.range_add]
  simpa only [List.length_range] using
    List.take_left (List.range n) ((List.range k).map (fun i => n+i))

theorem volume_eq (bits : List Bool) : volumeOf (load b bits) = volume b.h := b.volume_eq.symm

theorem records_eq : records (view b e) = e.count := by
  change e.bits.length / stride (volumeOf (load b e.bits)) = _
  rw [volume_eq,e.length_eq,Nat.mul_div_cancel _ (stride_positive b.cells_positive)]

theorem cells_eq : cells (view b e) = List.range (volume b.h) := by
  change bounded b.rows (volumeOf (load b e.bits)) = _
  rw [volume_eq]
  exact bounded_eq _ _ (BudgetVerify.cell_input_bound b)

theorem rules_eq : rules (view b e) = List.range e.count := by
  unfold rules
  rw [records_eq]
  exact bounded_eq b.rows _ (e.bounded.trans_eq b.full_rows.symm)

def up {n : ℕ} (p : P n) : Pair := (p.1.val,p.2.val)

theorem slot_value {n N : ℕ} (u : Evidence n N) (a : Fin u.count) (j : Slot n) :
    bit u.bits (a.val*stride n + (slotIndex n j).val) = u.get a j := by
  have he : a.val*stride n + (slotIndex n j).val = (address n u.count (a,j)).val := by
    change _ = (slotIndex n j).val + stride n * a.val
    rw [Nat.add_comm,Nat.mul_comm]
  rw [he,bit,List.get?_eq_get (show (address n u.count (a,j)).val < u.bits.length by
    rw [u.length_eq]; exact Fin.isLt _)]
  rfl

theorem black_eq (a : Fin e.count) (i : Fin (volume b.h)) :
    black (view b e) a.val i.val = e.get a (.inl i) := by
  have h := slot_value e a (.inl i)
  change bit e.bits (a.val*stride (volumeOf (load b e.bits))+i.val) = _
  rw [volume_eq]
  exact h

theorem white_eq (a : Fin e.count) (i : Fin (volume b.h)) :
    white (view b e) a.val i.val = e.get a (.inr (.inl i)) := by
  change bit e.bits (a.val*stride (volumeOf (load b e.bits))+(volumeOf (load b e.bits)+i.val)) = _
  rw [volume_eq]
  exact slot_value e a (.inr (.inl i))

theorem shift_eq (a : Fin e.count) (p : P (volume b.h)) :
    shift (view b e) a.val (up p) = e.get a (.inr (.inr p)) := by
  let n := volume b.h
  change bit e.bits (a.val*stride (volumeOf (load b e.bits))+
    (2*volumeOf (load b e.bits)+volumeOf (load b e.bits)*p.1.val+p.2.val)) = _
  rw [volume_eq]
  have h : (slotIndex n (.inr (.inr p))).val = n+(n+(p.2.val+n*p.1.val)) := rfl
  rw [← slot_value,h]
  congr 1
  dsimp only [n]; omega

theorem row_eq (v : Fin (2^volume b.h)) : bit b.rows v.val = b.rowBit v := by
  rw [bit,List.get?_eq_get (v.isLt.trans_eq b.full_rows.symm)]
  rfl

end Grid.FixedCheck
