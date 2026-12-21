import LayerLayout

namespace Andreev.Unroll

private theorem layerSize_pos {b L : ℕ} (hb : 0 < b) : 0 < layerSize b L :=
  Nat.mul_pos hb (Nat.succ_pos L)

private theorem offset_lt_layerSize {b L j : ℕ} (hj : j ≤ L) (a : Fin b) :
    b * j + a.val < layerSize b L := by
  calc
    b * j + a.val < b * j + b := Nat.add_lt_add_left a.isLt _
    _ = b * (j + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ layerSize b L := Nat.mul_le_mul_left b (Nat.succ_le_succ hj)

theorem bitPos_lt_basePos {b L T t j : ℕ} (ht : t ≤ T) (hj : j ≤ L) (a : Fin b) :
    bitPos b L t j a.val < basePos b L (T + 1) := by
  unfold bitPos basePos
  rw [Nat.add_assoc]
  calc
    layerSize b L * t + (b * j + a.val) < layerSize b L * t + layerSize b L :=
      Nat.add_lt_add_left (offset_lt_layerSize hj a) _
    _ = layerSize b L * (t + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ layerSize b L * (T + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ ht)

theorem timePos_bitPos {b L t j : ℕ} (hj : j ≤ L) (a : Fin b) :
    timePos b L (bitPos b L t j a.val) = t := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  unfold timePos bitPos basePos
  rw [Nat.add_assoc, Nat.mul_add_div (layerSize_pos hb),
    Nat.div_eq_of_lt (offset_lt_layerSize hj a), Nat.add_zero]

private theorem bitPos_mod_layerSize {b L t j : ℕ} (hj : j ≤ L) (a : Fin b) :
    bitPos b L t j a.val % layerSize b L = b * j + a.val := by
  unfold bitPos basePos
  rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (offset_lt_layerSize hj a)]

theorem colPos_bitPos {b L t j : ℕ} (hj : j ≤ L) (a : Fin b) :
    colPos b L (bitPos b L t j a.val) = j := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  unfold colPos
  rw [bitPos_mod_layerSize hj a, Nat.mul_add_div hb, Nat.div_eq_of_lt a.isLt, Nat.add_zero]

theorem symPos_bitPos {b L t j : ℕ} (hj : j ≤ L) (a : Fin b) :
    symPos b L (bitPos b L t j a.val) = a.val := by
  unfold symPos
  rw [bitPos_mod_layerSize hj a, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]

theorem timePos_le {b L T i : ℕ} (hb : 0 < b) (hi : i < basePos b L (T + 1)) :
    timePos b L i ≤ T := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (layerSize_pos (L := L) hb)).2
  simpa only [basePos, Nat.mul_comm] using hi

theorem colPos_le {b L i : ℕ} (hb : 0 < b) : colPos b L i ≤ L := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hb).2
  simpa only [layerSize, Nat.mul_comm] using Nat.mod_lt i (layerSize_pos (L := L) hb)

theorem symPos_lt {b L i : ℕ} (hb : 0 < b) : symPos b L i < b :=
  Nat.mod_lt _ hb

theorem bitPos_decode (b L i : ℕ) :
    bitPos b L (timePos b L i) (colPos b L i) (symPos b L i) = i := by
  unfold bitPos basePos timePos colPos symPos
  rw [Nat.add_assoc, Nat.add_comm (b * ((i % layerSize b L) / b)), Nat.mod_add_div,
    Nat.add_comm, Nat.mod_add_div]

theorem programPort_lt {b d : ℕ} (L m n T i : ℕ) (u : Port d b) :
    programPort L m n T i u < n + 1 + i := by
  unfold programPort
  split
  · unfold rowPort
    split
    · have hseed : seedPort m n (colPos b L i) ≤ n := by
        unfold seedPort
        split
        · exact Nat.le_refl _
        · exact Nat.min_le_right _ _
      omega
    · rename_i ht
      have hprev : timePos b L i - 1 + 1 = timePos b L i := by omega
      have hpos : bitPos b L (timePos b L i - 1)
          (min (locate d (colPos b L i) u.1) L) u.2.val < basePos b L (timePos b L i) := by
        rw [← hprev]
        exact bitPos_lt_basePos (Nat.le_refl _) (Nat.min_le_right _ _) u.2
      have hbase : basePos b L (timePos b L i) ≤ i := by
        unfold basePos timePos
        have h := Nat.mod_add_div i (layerSize b L)
        omega
      exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hpos hbase) _
  · rename_i hi
    have hpos : bitPos b L T 0 u.2.val < basePos b L (T + 1) :=
      bitPos_lt_basePos (Nat.le_refl _) (Nat.zero_le _) u.2
    exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hpos (Nat.le_of_not_gt hi)) _

#print axioms bitPos_lt_basePos
#print axioms timePos_bitPos
#print axioms colPos_bitPos
#print axioms symPos_bitPos
#print axioms timePos_le
#print axioms colPos_le
#print axioms symPos_lt
#print axioms bitPos_decode
#print axioms programPort_lt

end Andreev.Unroll
