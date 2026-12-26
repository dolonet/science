import Grid.RectReaderPort

/-! Register bounds for the streaming reader, valid also on malformed
inputs. An input cursor is an address and an unread view of the same
tape. Each bounded scan reuses its finite set of registers. -/
namespace Grid.RectReader
open ScanDigits BookTape

def readerWord (M : ℕ) := (M+2).size

def readerSlots : ℕ := 32

def readerScratch (M : ℕ) := 4*readerSlots*readerWord M

theorem readerWord_pos (M : ℕ) : 0 < readerWord M := Nat.size_pos.mpr (by omega)

theorem header_fields_bound {bits payload : List Bool} {h : Layout}
    (hr : headersRead bits = some (h,payload)) :
    h.bound ≤ bits.length ∧ h.terms ≤ bits.length ∧ h.dimension ≤ bits.length ∧
      h.cells ≤ bits.length ∧ h.digitWidth ≤ bits.length ∧ payload.length ≤ bits.length := by
  have he := (headersRead_exact bits h payload).mp hr
  have hh := congrArg List.length he
  simp only [List.length_append,headers_length] at hh
  omega

theorem unary_counter_step (M n : ℕ) (s : List Bool)
    (h : n+(true::s).length ≤ M) : n+1+s.length ≤ M := by
  simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using h

theorem cursor_bounds (M k : ℕ) (c : Cursor) (h : c.position+c.unread.length ≤ M) :
    (c.skip k).position ≤ M ∧ (c.skip k).unread.length ≤ M := by
  rw [(Cursor.skip_spec k c).1,(Cursor.skip_spec k c).2,List.length_drop]
  omega

theorem numeral_fits (k w : ℕ) (c : Cursor) (h : k ≤ w) :
    (c.read k 0).1 < 2 ^ w := by
  rw [(Cursor.read_spec k c 0).1]
  have he := (word_roundtrip (c.unread.take k)).2
  simp only [List.length_take] at he
  exact he.trans_le (Nat.pow_le_pow_right (by decide) ((min_le_left ..).trans h))

theorem header_and_width_fit {bits payload : List Bool} {h : Layout}
    (hr : headersRead bits = some (h,payload)) (hw : h.digitWidth = pointWidth h.cells) :
    let w := readerWord bits.length
    h.bound < 2^w ∧ h.terms < 2^w ∧ h.dimension < 2^w ∧ h.cells < 2^w ∧
      h.digitWidth ≤ w ∧ refsWidth h.bound ≤ w := by
  obtain ⟨hb,ht,hd,hm,_,_⟩ := header_fields_bound hr
  have hL : bits.length < 2^readerWord bits.length :=
    (Nat.le_add_right ..).trans_lt (Nat.lt_size_self _)
  have hp := readerWord_pos bits.length
  refine ⟨hb.trans_lt hL,ht.trans_lt hL,hd.trans_lt hL,hm.trans_lt hL,?_,?_⟩
  · rw [hw,pointWidth_eq,width]
    exact max_le (by omega) (Nat.size_le_size (by omega))
  · rw [refsWidth_eq,referenceWidth]
    exact Nat.size_le_size (by omega)

theorem mul_fits {x y a b : ℕ} (h : x < 2^a) (k : y < 2^b) : x*y < 2^(a+b) := by
  rw [pow_add]
  exact Nat.mul_lt_mul_of_le_of_lt h.le k (Nat.two_pow_pos _)

theorem point_block_counter_fits {bits payload : List Bool} {h : Layout}
    (hr : headersRead bits = some (h,payload)) :
    h.cells*(h.dimension*h.digitWidth) < 2 ^ (3*readerWord bits.length) := by
  let w := readerWord bits.length
  have hL : bits.length < 2^w := (Nat.le_add_right ..).trans_lt (Nat.lt_size_self _)
  obtain ⟨_,_,hd,hm,hw,_⟩ := header_fields_bound hr
  have H := mul_fits (hm.trans_lt hL) (mul_fits (hd.trans_lt hL) (hw.trans_lt hL))
  simpa only [show w+(w+w) = 3*w by omega] using H

theorem coordinate_numeral_fits {bits payload : List Bool} {h : Layout}
    (hr : headersRead bits = some (h,payload)) (hw : h.digitWidth = pointWidth h.cells)
    (r i : ℕ) : pointValue h payload r i < 2^readerWord bits.length := by
  apply numeral_fits h.digitWidth
  exact (header_and_width_fit hr hw).2.2.2.2.1

theorem maximum_fits {bits payload : List Bool} {h : Layout}
    (hr : headersRead bits = some (h,payload)) (hw : h.digitWidth = pointWidth h.cells) (i : ℕ) :
    axisMaximum h payload i < 2^readerWord bits.length := by
  let w := readerWord bits.length
  have hp : (0 : ℕ) < 2^w := Nat.two_pow_pos _
  have hi : axisMaximum h payload i ≤ 2^w-1 :=
    (maxLoop_le _ _ _ _).mpr ⟨Nat.zero_le _,fun j _ => by
      have H := coordinate_numeral_fits hr hw j i
      change pointValue h payload j i < 2^w at H
      omega⟩
  change axisMaximum h payload i < 2^w
  omega

theorem partial_product_fits {bits payload : List Bool} {h : Layout}
    (hr : headersRead bits = some (h,payload)) (hw : h.digitWidth = pointWidth h.cells)
    (i a : ℕ) (ha : a ≤ h.cells) : a*axisMaximum h payload i < 2^(2*readerWord bits.length) := by
  have hc := (header_and_width_fit hr hw).2.2.2.1
  simpa only [two_mul] using mul_fits (ha.trans_lt hc) (maximum_fits hr hw i)

theorem reader_payload {M : ℕ} (regs : List ℕ)
    (hlen : regs.length ≤ readerSlots) (hfit : ∀ a ∈ regs, a < 2^(4*readerWord M)) :
    let payload := Grid.Scan.bitsOf (4*readerWord M) regs
    payload.length ≤ readerScratch M ∧
      Grid.Scan.readWords (4*readerWord M) payload regs.length = regs := by
  refine ⟨?_,Grid.Scan.roundtrip _ _ hfit⟩
  unfold Grid.Scan.bitsOf readerScratch
  rw [join_length_uniform _ (4*readerWord M),List.length_map]
  · rw [show 4*readerSlots*readerWord M = readerSlots*(4*readerWord M) by ring]
    exact Nat.mul_le_mul_right _ hlen
  · intro l hl
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hl
    exact encode_length ..

theorem reader_logarithmic (M : ℕ) : readerScratch M = 128*(M+2).size := rfl

end Grid.RectReader
