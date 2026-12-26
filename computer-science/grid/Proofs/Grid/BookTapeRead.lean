import Grid.BookTapeCursor

/-! No parser here constructs a point list or a list of term references.
It follows ticket headers, skips uninterested fields, and decodes only
the requested coordinate, sign-list length, or indexed reference. -/
namespace Grid.BookTape
open Grid.ScanDigits
open Grid.Scan (Side)

structure Layout where
  bound : ℕ
  terms : ℕ
  dimension : ℕ
  cells : ℕ
  digitWidth : ℕ
  deriving Repr

def readLayout (bits : List Bool) : Layout × Cursor :=
  let (B, rest) := readUnary bits 0
  let (terms, rest) := readUnary rest 0
  let (d, m, w, rest) := readHeader rest
  (⟨B,terms,d,m,w⟩, ⟨rest,B+terms+d+m+w+5⟩)

theorem readLayout_spec {d m : ℕ} (B N : ℕ) (ps : Fin m → Point d) (rows : List (RawRow m)) :
    readLayout (tape B N ps rows) =
      (⟨B,rows.length,d,m,width N⟩,
       ⟨pointBits N ps ++ rowTape (referenceWidth B) rows,
        (headers B rows.length d m (width N)).length⟩) := by
  rw [headers_length]
  simp only [readLayout, tape, headers, readHeader, ScanDigits.header,
    List.append_assoc, readUnary_correct, zero_add]

/-- Values and forward distances are recorded from the same cursor. A caller
may make an independent access by returning that distance to the origin. -/
def readAt (c : Cursor) (off w : ℕ) : Access :=
  let pair := (c.skip off).read w 0
  ⟨pair.1,pair.2.position⟩

theorem readAt_prefix (points tail : List Bool) (pos off w : ℕ) (h : off+w ≤ points.length) :
    readAt ⟨points ++ tail,pos⟩ off w =
      ⟨decode ((points.drop off).take w), pos+off+w⟩ := by
  have hoff : off ≤ points.length := by omega
  have hw : w ≤ (points.drop off).length := by rw [List.length_drop]; omega
  have hoff' : off ≤ (points++tail).length := by
    rw [List.length_append]
    exact hoff.trans (Nat.le_add_right ..)
  have hw' : w ≤ (points.drop off ++ tail).length := by
    rw [List.length_append]
    exact hw.trans (Nat.le_add_right ..)
  dsimp only [readAt]
  rw [(Cursor.read_spec _ _ _).1, (Cursor.skip_spec _ _).1,
    List.drop_append_of_le_length hoff, List.take_append_of_le_length hw]
  rw [(Cursor.read_spec _ _ _).2, (Cursor.skip_spec _ _).2,
    (Cursor.skip_spec _ _).2, (Cursor.skip_spec _ _).1, List.drop_append_of_le_length hoff]
  rw [Nat.min_eq_left hoff', Nat.min_eq_left hw']
  rfl

def readCell (bits : List Bool) (r i : ℕ) : Option Access :=
  let (h,c) := readLayout bits
  if r < h.cells ∧ i < h.dimension then
    some (readAt c (r*(h.dimension*h.digitWidth)+i*h.digitWidth) h.digitWidth)
  else
    none

theorem readCell_spec {d m : ℕ} (B N : ℕ) (ps : Fin m → Point d) (rows : List (RawRow m))
    (r : Fin m) (i : Fin d) (h : 0 ≤ ps r i ∧ ps r i ≤ (N : ℤ)) :
    readCell (tape B N ps rows) r.val i.val =
      some ⟨(ps r i).toNat,(headers B rows.length d m (width N)).length +
        offset N r i + width N⟩ := by
  rw [readCell, readLayout_spec]
  simp only [r.isLt, i.isLt, and_self, if_true]
  change some (readAt _ (offset N r i) (width N)) = _
  rw [readAt_prefix _ _ _ _ _ (by simpa using offset_bound N r i)]
  have he : (coordinate N (pointBits N ps) r i).value = (ps r i).toNat := by
    have := congrArg Int.toNat (coordinate_value r i h)
    simpa using this
  simp only [coordinate, access_value] at he
  rw [he]

def openSign (bits : List Bool) (i : ℕ) (s : Side) : Option (ℕ × ℕ × Cursor) := do
  let (h,c) := readLayout bits
  if i < h.terms then
    let row ← seekRow (referenceWidth h.bound) i (c.skip (h.cells * (h.dimension*h.digitWidth)))
    (openRowSide (referenceWidth h.bound) s row).map (fun (n,c) => (n, referenceWidth h.bound,c))
  else
    none

theorem drop_row {m : ℕ} (rows : List (RawRow m)) (i : Fin rows.length) :
    rows.drop i.val = rows.get i :: rows.drop (i.val+1) := by
  induction rows with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih j

theorem openSign_spec {d m : ℕ} (B N : ℕ) (ps : Fin m → Point d) (rows : List (RawRow m))
    (i : Fin rows.length) (s : Side)
    (h : ∀ a ∈ rows, a.1.length ≤ B ∧ a.2.length ≤ B) :
    let w := referenceWidth B
    let a := rows.get i
    let lengthBefore := (headers B rows.length d m (width N)).length +
      (pointBits N ps).length + (rowTape w (rows.take i.val)).length
    openSign (tape B N ps rows) i.val s =
      some ((selected a s).length, w, ⟨references w (selected a s) ++
        sideTail w a (rowTape w (rows.drop (i.val+1))) s,lengthBefore+sideOffset w a s⟩) := by
  dsimp only [openSign]
  rw [readLayout_spec]
  dsimp only
  rw [if_pos i.isLt]
  let w := referenceWidth B
  have hf : B < 2 ^ w :=
    (Nat.le_add_right B 2).trans_lt (Nat.lt_size_self (B+2))
  have hs : ∀ a ∈ rows, a.1.length < 2^w ∧ a.2.length < 2^w := fun a ha =>
    ⟨(h a ha).1.trans_lt hf, (h a ha).2.trans_lt hf⟩
  have hb := skip_prefix (pointBits N ps) (rowTape w rows)
    ((headers B rows.length d m (width N)).length)
  rw [pointBits_length] at hb
  have hseek := seekRow_spec rows i.val i.isLt.le []
    ((headers B rows.length d m (width N)).length + (pointBits N ps).length) hs
  rw [pointBits_length] at hseek
  simp only [List.append_nil] at hseek
  rw [hb, hseek]
  simp only [Bind.bind, Option.bind]
  rw [drop_row rows i, rowTape_cons]
  have hh := hs (rows.get i) (List.get_mem ..)
  rw [openRowSide_spec _ _ _ _ hh.1 hh.2]
  simp only [Option.map_some, pointBits_length, w]
  rfl

def readSignLength (bits : List Bool) (i : ℕ) (s : Side) : Option Access :=
  (openSign bits i s).map fun (v,_,c) => ⟨v,c.position⟩

def readRef (bits : List Bool) (i : ℕ) (s : Side) (j : ℕ) : Option Access := do
  let (a,w,c) ← openSign bits i s
  if j < a then
    some (readAt c (j*w) w)
  else
    none

theorem reference_field {m : ℕ} (w : ℕ) (xs : List (Fin m)) (j : Fin xs.length) :
    ((references w xs).drop (j.val*w)).take w = encode w (xs.get j).val := by
  unfold references
  let L := xs.map fun k => encode w k.val
  have h : ∀ a ∈ L, a.length = w := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact encode_length ..
  simpa [L, List.get_map] using
    join_field L w h (Fin.cast (by simp [L]) j)

theorem readRef_spec {d m : ℕ} (B N : ℕ) (ps : Fin m → Point d) (rows : List (RawRow m))
    (i : Fin rows.length) (s : Side) (j : Fin (selected (rows.get i) s).length)
    (h : ∀ a ∈ rows, a.1.length ≤ B ∧ a.2.length ≤ B) (hm : m ≤ B) :
    let w := referenceWidth B
    let lengthBefore := (headers B rows.length d m (width N)).length +
      (pointBits N ps).length + (rowTape w (rows.take i.val)).length +
      sideOffset w (rows.get i) s
    readRef (tape B N ps rows) i.val s j.val =
      some ⟨((selected (rows.get i) s).get j).val, lengthBefore + j.val*w+w⟩ := by
  dsimp only [readRef]
  rw [openSign_spec B N ps rows i s h]
  simp only [Bind.bind, Option.bind, j.isLt, if_true]
  rw [readAt_prefix]
  · rw [reference_field, decode_encode]
    exact (((selected (rows.get i) s).get j).isLt.trans_le hm).trans_le
      ((Nat.le_add_right B 2).trans (Nat.lt_size_self (B+2)).le)
  · rw [references_length, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)

end Grid.BookTape
