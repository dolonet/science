import PrivatePanel

namespace Andreev.Bit

open DG29.TraceControls

variable {r n s : ℕ}

def leftSlot (cut : r+n ≤ s) : Fin r ↪ Fin s where
  toFun i := Fin.castLE cut (Fin.castAdd n i)
  inj' _ _ h := Fin.ext (congrArg (@Fin.val s) h)

def rightSlot (cut : r+n ≤ s) : Fin n ↪ Fin s where
  toFun i := Fin.castLE cut (Fin.natAdd r i)
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val s) h))

theorem rightSlot_free (cut : r+n ≤ s) (i : Fin n) : ¬ (rightSlot cut i).val < r :=
  Nat.not_lt_of_le (Nat.le_add_right r i.val)

def pinWord (s : ℕ) (p : Fin r → Bit) (i : Fin s) : Bit :=
  if h : i.val < r then p ⟨i.val,h⟩ else 0

def readPins (p : Fin r → Bit) (i : Fin r) : Bool := scalarBit.symm (p i)

def jointInput (s : ℕ) (p : Fin r → Bit) (x : Fin n → Bool) (i : Fin s) : Bool :=
  if h : i.val < r+n then Fin.append (readPins p) x ⟨i.val,h⟩ else false

theorem joint_prefix (cut : r+n ≤ s) (p : Fin r → Bit) (x : Fin n → Bool) :
    (fun j => jointInput s p x (Fin.castLE cut j)) = Fin.append (readPins p) x := by
  funext j
  exact dif_pos j.isLt

theorem joint_right (cut : r+n ≤ s) (p : Fin r → Bit) (x : Fin n → Bool) (i : Fin n) :
    jointInput s p x (rightSlot cut i) = x i :=
  (congrFun (joint_prefix cut p x) (Fin.natAdd r i)).trans (Fin.append_right _ _ i)

theorem joint_pins (p : Fin r → Bit) (x : Fin n → Bool) :
    MatchesPins (fun i => i.val < r) (pinWord s p) (jointInput s p x) := by
  intro i hi
  have lt : i.val < r+n := hi.trans_le (Nat.le_add_right _ _)
  rw [jointInput, dif_pos lt, pinWord, dif_pos hi]
  change scalarBit (Fin.append (readPins p) x (Fin.castAdd n ⟨i.val,hi⟩)) = _
  rw [Fin.append_left]
  exact scalarBit.apply_symm_apply _

theorem joint_unique (cut : r+n ≤ s) (p : Fin r → Bit) (z : Fin s → Bool)
    (pins : MatchesPins (fun i => i.val < r) (pinWord s p) z)
    (zeros : ∀ i, r+n ≤ i.val → z i = false) :
    jointInput s p (fun i => z (rightSlot cut i)) = z := by
  have front (i : Fin (r+n)) :
      Fin.append (readPins p) (fun j => z (rightSlot cut j)) i = z (Fin.castLE cut i) := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      have h := pins (leftSlot cut j) j.isLt
      rw [pinWord, dif_pos (show (leftSlot cut j).val < r from j.isLt)] at h
      exact scalarBit.symm_apply_eq.mpr h.symm
    · exact fun j => Fin.append_right _ _ j
  funext i
  rw [jointInput]
  split
  · exact front _
  · exact (zeros i (by omega)).symm

#print axioms rightSlot_free
#print axioms joint_prefix
#print axioms joint_right
#print axioms joint_pins
#print axioms joint_unique

end Andreev.Bit
