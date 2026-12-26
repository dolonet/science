import Grid.BookTapeFormat

/-! A reader follows an input suffix and its position. Only the cursor,
remaining field width, and current numeral are live when reading a word. -/
namespace Grid.BookTape
open Grid.ScanDigits Grid.Scan

theorem skip_prefix (a b : List Bool) (pos : ℕ) :
    (⟨a++b,pos⟩ : Cursor).skip a.length = ⟨b,pos+a.length⟩ := by
  induction a generalizing pos with
  | nil => simp [Cursor.skip]
  | cons x a ih =>
    simp only [List.cons_append, List.length_cons, Cursor.skip]
    change (⟨a++b,pos+1⟩ : Cursor).skip a.length = ⟨b,pos+(a.length+1)⟩
    rw [ih]
    simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem read_prefix (w x pos : ℕ) (tail : List Bool) (h : x < 2 ^ w) :
    (⟨encode w x ++ tail,pos⟩ : Cursor).read w 0 = (x,⟨tail,pos+w⟩) := by
  have ht : (List.take w (encode w x ++ tail)) = encode w x := by
    simpa only [encode_length] using List.take_left (encode w x) tail
  apply Prod.ext
  · rw [(Cursor.read_spec _ _ _).1]
    change decode (List.take w (encode w x ++ tail)) = x
    rw [ht, decode_encode h]
  · rw [(Cursor.read_spec _ _ _).2]
    simpa only [encode_length] using skip_prefix (encode w x) tail pos

def takeTag (c : Cursor) (tag : Bool) : Option Cursor :=
  if c.unread.head? = some tag then some (c.skip 1) else none

@[simp] theorem takeTag_spec (tag : Bool) (tail : List Bool) (pos : ℕ) :
    takeTag ⟨tag::tail,pos⟩ tag = some ⟨tail,pos+1⟩ := by
  simp [takeTag, Cursor.skip]

def openSide (w : ℕ) (tag : Bool) (c : Cursor) : Option (ℕ × Cursor) :=
  (takeTag c tag).map (fun c => c.read w 0)

def skipSide (w : ℕ) (tag : Bool) (c : Cursor) : Option Cursor :=
  (openSide w tag c).map (fun (n,c) => c.skip (n*w))

theorem openSide_spec {m w : ℕ} (a : List (Fin m)) (tag : Bool)
    (tail : List Bool) (pos : ℕ) (h : a.length < 2^w) :
    openSide w tag ⟨sideBits w tag a ++ tail,pos⟩ =
      some (a.length, ⟨references w a ++ tail,pos+1+w⟩) := by
  simp [openSide, sideBits, List.append_assoc, read_prefix _ _ _ _ h]

theorem skipSide_spec {m w : ℕ} (a : List (Fin m)) (tag : Bool)
    (tail : List Bool) (pos : ℕ) (h : a.length < 2^w) :
    skipSide w tag ⟨sideBits w tag a ++ tail,pos⟩ =
      some ⟨tail,pos+(sideBits w tag a).length⟩ := by
  unfold skipSide
  rw [openSide_spec _ _ _ _ h]
  have hs := skip_prefix (references w a) tail (pos+1+w)
  rw [references_length] at hs
  exact congrArg some (by simpa only [sideBits_length, Nat.add_assoc] using hs)

def skipRow (w : ℕ) (c : Cursor) : Option Cursor := do
  let c ← takeTag c true
  let c ← skipSide w false c
  skipSide w true c

theorem skipRow_spec {m w : ℕ} (a : RawRow m) (tail : List Bool) (pos : ℕ)
    (hp : a.1.length < 2^w) (hn : a.2.length < 2^w) :
    skipRow w ⟨rowBits w a ++ tail,pos⟩ =
      some ⟨tail,pos+(rowBits w a).length⟩ := by
  simp only [skipRow, rowBits, List.cons_append, List.append_assoc, takeTag_spec]
  change ((skipSide w false ⟨sideBits w false a.1 ++ (sideBits w true a.2 ++ tail),pos+1⟩).bind
    (skipSide w true)) = _
  rw [skipSide_spec _ _ _ _ hp, Option.some_bind, skipSide_spec _ _ _ _ hn]
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def seekRow (w : ℕ) : ℕ → Cursor → Option Cursor
  | 0, c => some c
  | j+1, c =>
    match skipRow w c with
    | none => none
    | some c => seekRow w j c

theorem seekRow_spec {m w : ℕ} (rows : List (RawRow m)) (j : ℕ) (hj : j ≤ rows.length)
    (tail : List Bool) (pos : ℕ)
    (h : ∀ a ∈ rows, a.1.length < 2^w ∧ a.2.length < 2^w) :
    seekRow w j ⟨rowTape w rows ++ tail,pos⟩ =
      some ⟨rowTape w (rows.drop j) ++ tail,pos+(rowTape w (rows.take j)).length⟩ := by
  induction j generalizing rows pos with
  | zero => simp [seekRow, rowTape]
  | succ j ih =>
    cases rows with
    | nil => simp at hj
    | cons a t =>
      obtain ⟨hp, hn⟩ := h a (by simp)
      rw [seekRow, rowTape_cons, List.append_assoc, skipRow_spec _ _ _ hp hn]
      have ht := ih t (Nat.le_of_succ_le_succ hj) (pos+(rowBits w a).length) (fun a ha => h a (by simp [ha]))
      change seekRow w j ⟨rowTape w t ++ tail,pos+(rowBits w a).length⟩ = _
      rw [ht]
      simp only [List.drop, List.take, rowTape_cons, List.length_append, Nat.add_assoc]

def selected {m : ℕ} (r : RawRow m) : Side → List (Fin m)
  | .pos => r.1
  | .neg => r.2

def sideOffset {m : ℕ} (w : ℕ) (r : RawRow m) : Side → ℕ
  | .pos => 1+1+w
  | .neg => 1+(sideBits w false r.1).length+1+w

def sideTail {m : ℕ} (w : ℕ) (r : RawRow m) (tail : List Bool) : Side → List Bool
  | .pos => sideBits w true r.2 ++ tail
  | .neg => tail

def openRowSide (w : ℕ) (s : Side) (c : Cursor) : Option (ℕ × Cursor) := do
  let c ← takeTag c true
  match s with
  | .pos => openSide w false c
  | .neg =>
    let c ← skipSide w false c
    openSide w true c

theorem openRowSide_spec {m w : ℕ} (a : RawRow m) (s : Side) (tail : List Bool) (pos : ℕ)
    (hp : a.1.length < 2^w) (hn : a.2.length < 2^w) :
    openRowSide w s ⟨rowBits w a ++ tail,pos⟩ =
      some ((selected a s).length,
        ⟨references w (selected a s) ++ sideTail w a tail s,pos+sideOffset w a s⟩) := by
  cases s
  · simp [openRowSide, rowBits, List.append_assoc, openSide_spec _ _ _ _ hp,
      selected, sideTail, sideOffset, Nat.add_assoc]
  · simp [openRowSide, rowBits, List.append_assoc, skipSide_spec _ _ _ _ hp,
      openSide_spec _ _ _ _ hn, selected, sideTail, sideOffset, Nat.add_assoc]

end Grid.BookTape
