import Grid.RectReaderSpace

/-! Prefix allocations for the head walks. On a correct header the
same bounds apply even if a later record or coordinate test fails. -/
namespace Grid.RectReader
open ScanDigits BookTape

theorem cursor_span (k : ℕ) (c : Cursor) :
    (c.skip k).position+(c.skip k).unread.length = c.position+c.unread.length := by
  rw [(Cursor.skip_spec k c).1,(Cursor.skip_spec k c).2,List.length_drop]
  omega

theorem cursor_read_span (k : ℕ) (c : Cursor) :
    (c.read k 0).2.position+(c.read k 0).2.unread.length = c.position+c.unread.length := by
  rw [(Cursor.read_spec k c 0).2,cursor_span]

def headerWords (h : Layout) : List ℕ :=
  [h.bound,h.terms,h.dimension,h.cells,h.digitWidth]

theorem headerWords_fits {bits payload : List Bool} {h : Layout}
    (hr : headersRead bits = some (h,payload)) (hw : h.digitWidth = pointWidth h.cells) :
    ∀ a ∈ headerWords h, a < 2 ^ readerWord bits.length := by
  obtain ⟨hb,ht,hd,hm,hw',_⟩ := header_and_width_fit hr hw
  intro a ha
  simp only [headerWords,List.mem_cons,List.mem_nil_iff,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · exact hb
  · exact ht
  · exact hd
  · exact hm
  · exact hw'.trans_lt (Nat.lt_two_pow _)

def coordinateFrame (h : Layout) (payload : List Bool) (row axis taken : ℕ) : List ℕ :=
  let off := pointOffset h row axis
  let r := ((⟨payload,0⟩ : Cursor).skip off).read taken 0
  headerWords h ++ [row,axis,taken,off,r.1,r.2.position]

theorem coordinateFrame_fits {bits payload : List Bool} {h : Layout}
    (hr : headersRead bits = some (h,payload)) (hw : h.digitWidth = pointWidth h.cells)
    (r : Fin h.cells) (i : Fin h.dimension) (j : ℕ) (hj : j ≤ h.digitWidth) :
    ∀ a ∈ coordinateFrame h payload r.val i.val j, a < 2 ^ (4*readerWord bits.length) := by
  let W := readerWord bits.length
  let c : Cursor := ⟨payload,0⟩
  let off := pointOffset h r.val i.val
  let v := (c.skip off).read j 0
  have hw₁ : 2^W ≤ 2^(4*W) := Nat.pow_le_pow_right (by decide) (by omega)
  have hw₃ : 2^(3*W) ≤ 2^(4*W) := Nat.pow_le_pow_right (by decide) (by omega)
  have hspan : v.2.position+v.2.unread.length = payload.length := by
    rw [cursor_read_span,cursor_span]
    exact Nat.zero_add _
  obtain ⟨_,_,hd,hm,hw',_⟩ := header_and_width_fit hr hw
  obtain ⟨_,_,_,_,_,hl⟩ := header_fields_bound hr
  intro a ha
  simp only [coordinateFrame,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at ha
  rcases ha with hheader | (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact (headerWords_fits hr hw a hheader).trans_le hw₁
  · exact (r.isLt.trans hm).trans_le hw₁
  · exact (i.isLt.trans hd).trans_le hw₁
  · exact (hj.trans hw').trans_lt ((Nat.lt_two_pow W).trans_le hw₁)
  · have H := Nat.le_trans (Nat.le_add_right off h.digitWidth) (point_range h r i)
    exact (H.trans_lt (point_block_counter_fits hr)).trans_le hw₃
  · exact ((numeral_fits j h.digitWidth (c.skip off) hj).trans_le
      (Nat.pow_le_pow_right (by decide) hw')).trans_le hw₁
  · have hm' : v.2.position ≤ bits.length := (by omega : v.2.position ≤ payload.length).trans hl
    exact (hm'.trans_lt ((Nat.le_add_right ..).trans_lt (Nat.lt_size_self _))).trans_le hw₁

def referenceFrame (h : Layout) (c : Cursor) (term remaining taken : ℕ) : List ℕ :=
  let r := c.read taken 0
  headerWords h ++ [term,remaining,taken,c.position,r.1,r.2.position]

theorem referenceFrame_fits {bits payload : List Bool} {h : Layout}
    (hr : headersRead bits = some (h,payload)) (hw : h.digitWidth = pointWidth h.cells)
    (c : Cursor) (hspan : c.position+c.unread.length ≤ bits.length)
    (t k j : ℕ) (ht : t ≤ h.terms) (hk : k ≤ h.bound) (hj : j ≤ refsWidth h.bound) :
    ∀ a ∈ referenceFrame h c t k j, a < 2 ^ (4*readerWord bits.length) := by
  let W := readerWord bits.length
  have hw₁ : 2^W ≤ 2^(4*W) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp : bits.length < 2^W := (Nat.le_add_right ..).trans_lt (Nat.lt_size_self _)
  have hpos := cursor_read_span j c
  obtain ⟨hb,ht',_,_,_,hw'⟩ := header_and_width_fit hr hw
  intro a ha
  simp only [referenceFrame,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at ha
  rcases ha with hheader | (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact (headerWords_fits hr hw a hheader).trans_le hw₁
  · exact (ht.trans_lt ht').trans_le hw₁
  · exact (hk.trans_lt hb).trans_le hw₁
  · exact (hj.trans hw').trans_lt ((Nat.lt_two_pow W).trans_le hw₁)
  · exact (Nat.le_trans (Nat.le_add_right ..) hspan).trans_lt (hp.trans_le hw₁)
  · exact ((numeral_fits j _ c hj).trans_le (Nat.pow_le_pow_right (by decide) hw')).trans_le hw₁
  · exact (by omega : (c.read j 0).2.position ≤ bits.length).trans_lt (hp.trans_le hw₁)

/-- The two kinds of head-walk frames can be reserved together. The
remaining outer counters have the room between the 22 explicit fields
and the total declared register capacity. -/
theorem read_frames {bits payload : List Bool} {h : Layout}
    (hr : headersRead bits = some (h,payload)) (hw : h.digitWidth = pointWidth h.cells)
    (r : Fin h.cells) (i : Fin h.dimension) (j : ℕ) (hj : j ≤ h.digitWidth)
    (c : Cursor) (hspan : c.position+c.unread.length ≤ bits.length)
    (t k u : ℕ) (ht : t ≤ h.terms) (hk : k ≤ h.bound) (hu : u ≤ refsWidth h.bound) :
    let regs := coordinateFrame h payload r.val i.val j ++ referenceFrame h c t k u
    let pack := Grid.Scan.bitsOf (4*readerWord bits.length) regs
    pack.length ≤ readerScratch bits.length ∧
      Grid.Scan.readWords (4*readerWord bits.length) pack regs.length = regs := by
  apply reader_payload
  · change 22 ≤ 32
    decide
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact coordinateFrame_fits hr hw r i j hj a ha
    · exact referenceFrame_fits hr hw c hspan t k u ht hk hu a ha

end Grid.RectReader
