import Grid.RectReaderFields

/-! Read a coordinate directly from the point block. The function
returning all decoded points is used only in the correctness theorem. -/
namespace Grid.RectReader
open ScanDigits BookTape

def pointOffset (h : Layout) (r i : ℕ) :=
  r * (h.dimension*h.digitWidth) + i*h.digitWidth

def pointValue (h : Layout) (bits : List Bool) (r i : ℕ) :=
  (access bits (pointOffset h r i) h.digitWidth).value

def decodedPoints (h : Layout) (bits : List Bool) (r : Fin h.cells) : Point h.dimension :=
  fun i => Int.ofNat (pointValue h bits r.val i.val)

private theorem chunk_join (n w : ℕ) (bits : List Bool) (hb : bits.length = n*w) :
    (List.ofFn fun i : Fin n => (bits.drop (i.val*w)).take w).join = bits := by
  induction n generalizing bits with
  | zero =>
    have he : bits = [] := List.length_eq_zero.mp (by simpa using hb)
    simp [he]
  | succ n ih =>
    rw [List.ofFn_succ,List.join_cons]
    have hlen : (bits.drop w).length = n*w := by
      rw [List.length_drop,hb,Nat.succ_mul,Nat.add_sub_cancel]
    have he : (List.ofFn fun i : Fin n => (bits.drop (i.succ.val*w)).take w) =
        List.ofFn (fun i : Fin n => ((bits.drop w).drop (i.val*w)).take w) := by
      apply congrArg List.ofFn
      funext i
      simp only [List.drop_drop,Fin.val_succ,Nat.succ_mul]
    rw [he,ih _ hlen]
    simpa only [Fin.val_zero,Nat.zero_mul,List.drop_zero] using List.take_append_drop w bits

private theorem field_fits {d w i : ℕ} (hi : i < d) : i*w+w ≤ d*w := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right w hi

theorem point_range (h : Layout) (r : Fin h.cells) (i : Fin h.dimension) :
    pointOffset h r.val i.val + h.digitWidth ≤ h.cells*(h.dimension*h.digitWidth) := by
  unfold pointOffset
  rw [Nat.add_assoc]
  apply (Nat.add_le_add_left (field_fits i.isLt) _).trans
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ r.isLt

theorem pointValue_block (h : Layout) (block rest : List Bool)
    (hlen : block.length = h.cells*(h.dimension*h.digitWidth))
    (r : Fin h.cells) (i : Fin h.dimension) :
    pointValue h (block ++ rest) r.val i.val =
      decode ((block.drop (pointOffset h r.val i.val)).take h.digitWidth) := by
  have hw : pointOffset h r.val i.val + h.digitWidth ≤ block.length := hlen.symm ▸ point_range h r i
  have hi : pointOffset h r.val i.val ≤ block.length := by omega
  have hj : h.digitWidth ≤ (block.drop (pointOffset h r.val i.val)).length := by
    rw [List.length_drop]
    omega
  rw [pointValue,access_value,List.drop_append_of_le_length hi,List.take_append_of_le_length hj]

theorem decoded_pointBits (h : Layout) (block rest : List Bool)
    (hw : h.digitWidth = width h.cells) (hb : block.length = h.cells*(h.dimension*h.digitWidth)) :
    pointBits h.cells (decodedPoints h (block ++ rest)) = block := by
  let w := h.digitWidth
  let d := h.dimension
  let chunk := fun r : Fin h.cells => (block.drop (r.val*(d*w))).take (d*w)
  have clen (r : Fin h.cells) : (chunk r).length = d*w := by
    simp only [chunk,List.length_take,List.length_drop,hb,min_eq_left_iff]
    have he := Nat.mul_le_mul_right (d*w) r.isLt
    rw [Nat.succ_mul] at he
    exact Nat.le_sub_of_add_le (by simpa [d,w,Nat.add_comm] using he)
  have row_eq (r : Fin h.cells) : ScanDigits.rowBits (width h.cells) (decodedPoints h (block ++ rest) r) = chunk r := by
    unfold ScanDigits.rowBits
    rw [← hw,← chunk_join d w (chunk r) (clen r)]
    congr 1
    apply congrArg List.ofFn
    funext i
    change encode h.digitWidth (pointValue h (block ++ rest) r.val i.val) = _
    rw [pointValue_block h block rest hb r i]
    have e : ((chunk r).drop (i.val*w)).take w =
        (block.drop (pointOffset h r.val i.val)).take h.digitWidth := by
      dsimp only [chunk,pointOffset]
      simp only [List.drop_take,List.take_take,List.drop_drop]
      have hi : i.val*w+w ≤ d*w := field_fits i.isLt
      rw [Nat.min_eq_left (show w ≤ d*w-i.val*w by omega)]
      simp only [d,w,Nat.add_comm]
    have le : h.digitWidth ≤ (block.drop (pointOffset h r.val i.val)).length := by
      rw [List.length_drop,hb]
      exact Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using point_range h r i)
    rw [e]
    have he := (word_roundtrip ((block.drop (pointOffset h r.val i.val)).take h.digitWidth)).1
    simpa only [List.length_take,Nat.min_eq_left le] using he
  unfold pointBits
  simp only [row_eq]
  exact chunk_join h.cells (d*w) block hb

theorem pointValue_printed {d m B : ℕ} (p : Fin m → Point d) (rest : List Bool)
    (r : Fin m) (i : Fin d) (hp : 0 ≤ p r i ∧ p r i ≤ (m : ℤ)) :
    (pointValue ⟨B,0,d,m,width m⟩ (pointBits m p ++ rest) r.val i.val : ℤ) = p r i := by
  let h : Layout := ⟨B,0,d,m,width m⟩
  change (pointValue h (pointBits m p ++ rest) r.val i.val : ℤ) = p r i
  rw [pointValue_block h (pointBits m p) rest (pointBits_length m p) r i]
  simpa only [coordinate,access_value,offset,pointOffset,h] using coordinate_value r i hp

end Grid.RectReader
