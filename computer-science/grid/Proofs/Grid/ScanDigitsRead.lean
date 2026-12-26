import Grid.ScanDigitsTape

/-! A coordinate access moves from the tape origin, skips the preceding fields,
and decodes the target field in a single forward traversal. The cursor's suffix
represents the unread part of the read-only input. It is not a work buffer. -/
namespace Grid.ScanDigits

structure Cursor where
  unread : List Bool
  position : ℕ

def Cursor.skip : (count : ℕ) → Cursor → Cursor
  | 0, c => c
  | _ + 1, ⟨[], pos⟩ => ⟨[], pos⟩
  | j + 1, ⟨_ :: l, pos⟩ => skip j ⟨l, pos + 1⟩

theorem Cursor.skip_spec (j : ℕ) (c : Cursor) :
    (c.skip j).unread = c.unread.drop j ∧
    (c.skip j).position = c.position + min j c.unread.length := by
  induction j generalizing c with
  | zero => simp [Cursor.skip]
  | succ j ih =>
    obtain ⟨l, pos⟩ := c
    cases l with
    | nil => simp [Cursor.skip]
    | cons b l =>
      simpa [Cursor.skip, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, min_add_add_right] using
        ih ⟨l, pos + 1⟩

def Cursor.read : (count : ℕ) → Cursor → ℕ → ℕ × Cursor
  | 0, c, a => (a, c)
  | _ + 1, ⟨[], pos⟩, a => (a, ⟨[], pos⟩)
  | j + 1, ⟨b :: l, pos⟩, a => read j ⟨l, pos + 1⟩ (shiftBit a b)

theorem Cursor.read_spec (j : ℕ) (c : Cursor) (a : ℕ) :
    (c.read j a).1 = (c.unread.take j).foldl shiftBit a ∧
    (c.read j a).2 = c.skip j := by
  induction j generalizing c a with
  | zero => simp [Cursor.read, Cursor.skip]
  | succ j ih =>
    obtain ⟨l, pos⟩ := c
    cases l with
    | nil => simp [Cursor.read, Cursor.skip]
    | cons b l =>
      exact ih ⟨l, pos + 1⟩ (shiftBit a b)

structure Access where
  value : ℕ
  forward : ℕ
  deriving Repr

/-- Each call begins and ends at the tape origin. -/
def Access.moves (a : Access) : ℕ := 2 * a.forward

def access (l : List Bool) (start w : ℕ) : Access :=
  let c : Cursor := ⟨l, 0⟩
  let r := (c.skip start).read w 0
  ⟨r.1, r.2.position⟩

theorem access_value (l : List Bool) (start w : ℕ) :
    (access l start w).value = decode ((l.drop start).take w) := by
  dsimp only [access]
  rw [(Cursor.read_spec _ _ _).1, (Cursor.skip_spec _ _).1]
  rfl

theorem access_forward {l : List Bool} {start w : ℕ} (h : start + w ≤ l.length) :
    (access l start w).forward = start + w := by
  dsimp only [access]
  rw [(Cursor.read_spec _ _ _).2, (Cursor.skip_spec _ _).2,
    (Cursor.skip_spec _ _).2, (Cursor.skip_spec _ _).1, List.length_drop]
  rw [Nat.min_eq_left (show start ≤ l.length by omega),
    Nat.min_eq_left (show w ≤ l.length - start by omega)]
  simp

def coordinate {d m : ℕ} (N : ℕ) (l : List Bool) (r : Fin m) (i : Fin d) : Access :=
  access l (offset N r i) (width N)

theorem coordinate_value {d m N : ℕ} {p : Fin m → Point d} (r : Fin m) (i : Fin d)
    (h : 0 ≤ p r i ∧ p r i ≤ (N : ℤ)) :
    ((coordinate N (pointBits N p) r i).value : ℤ) = p r i := by
  have hn : (p r i).toNat ≤ N := by
    simpa using Int.toNat_le_toNat h.2
  have hw : N < 2 ^ width N := (Nat.lt_size_self N).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (le_max_right ..))
  unfold coordinate
  rw [access_value, pointBits_field, decode_encode (hn.trans_lt hw), Int.toNat_of_nonneg h.1]

theorem coordinate_moves {d m N : ℕ} (p : Fin m → Point d) (r : Fin m) (i : Fin d) :
    (coordinate N (pointBits N p) r i).moves =
      2 * (offset N r i + width N) := by
  unfold coordinate Access.moves
  rw [access_forward]
  simpa using offset_bound N r i

theorem coordinate_bound {d m N : ℕ} (p : Fin m → Point d) (r : Fin m) (i : Fin d) :
    (coordinate N (pointBits N p) r i).moves ≤ 2 * (pointBits N p).length := by
  rw [coordinate_moves, pointBits_length]
  exact Nat.mul_le_mul_left 2 (offset_bound N r i)

theorem acc_le_fold (l : List Bool) (a : ℕ) : a ≤ l.foldl shiftBit a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    have h : a ≤ shiftBit a b := by unfold shiftBit; omega
    exact h.trans (ih _)

theorem decoded_prefix_le (l : List Bool) (j : ℕ) :
    decode (l.take j) ≤ decode l := by
  unfold decode
  conv_rhs => rw [← List.take_append_drop j l, List.foldl_append]
  exact acc_le_fold _ _

/-- The incomplete field register is bounded by the value of the target field. -/
theorem coordinate_partial_bound {d m N : ℕ} {p : Fin m → Point d} (r : Fin m)
    (i : Fin d) (h : 0 ≤ p r i ∧ p r i ≤ (N : ℤ)) (j : ℕ) (hj : j ≤ width N) :
    (access (pointBits N p) (offset N r i) j).value ≤ N := by
  rw [access_value]
  have htake : (((pointBits N p).drop (offset N r i)).take (width N)).take j =
      ((pointBits N p).drop (offset N r i)).take j := by
    rw [List.take_take, Nat.min_eq_left hj]
  rw [← htake]
  have hv := coordinate_value r i h
  have hc : (coordinate N (pointBits N p) r i).value ≤ N :=
    Int.ofNat_le.mp (hv ▸ h.2)
  exact (decoded_prefix_le _ _).trans (by simpa only [coordinate, access_value] using hc)

end Grid.ScanDigits
