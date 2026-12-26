import Grid.BookTapeCorrect

/-! Working bit widths for the typed-input reader. The read-only suffix is
represented by an input-head position. A reference word is consumed in
one pass with a digit counter and a numeral register. -/
namespace Grid.BookTape
open Grid.ScanDigits Grid.Physical Grid.Succinct Grid.SuccinctCost
open Grid.Scan (Tape Side)

variable {d B : ℕ} {X : Finset (Fin d → ℤ)}
variable {l : List (Raw (Fin d) B)} {D : Tape X l}

def wordBits (M : ℕ) := (M+2).size

theorem size_le_nat (x : ℕ) : x.size ≤ x := by
  apply Nat.size_le.mpr
  induction x with
  | zero => decide
  | succ x ih =>
    rw [pow_succ]
    have hp : 0 < 2^x := Nat.pow_pos (by decide)
    omega

theorem header_registers (F : Book D) :
    let M := (bookTape F).length
    let W := wordBits M
    (∀ x ∈ [B, l.length, d, X.card, width X.card], x.size ≤ W) ∧
      referenceWidth B ≤ W ∧ width X.card ≤ W := by
  dsimp only
  let M := (bookTape F).length
  have hb : B ≤ M := bookTape_bound F
  have hc : X.card ≤ M := D.listing.cells.trans hb
  have ht : l.length ≤ M := D.listing.terms.trans hb
  have hd : d ≤ M := (by simpa using D.listing.dim : d ≤ B).trans hb
  have hW : M.size ≤ wordBits M :=
    Nat.size_le_size (Nat.le_add_right ..)
  have h₁ : 1 ≤ wordBits M := Nat.size_pos.mpr (by omega)
  have hWc : width X.card ≤ wordBits M :=
    max_le h₁ ((Nat.size_le_size hc).trans hW)
  refine ⟨?_, Nat.size_le_size (Nat.add_le_add_right hb 2), hWc⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact (Nat.size_le_size hb).trans hW
  · exact (Nat.size_le_size ht).trans hW
  · exact (Nat.size_le_size hd).trans hW
  · exact (Nat.size_le_size hc).trans hW
  · exact (Nat.size_le_size (show width X.card ≤ M+2 by
      exact hWc.trans (size_le_nat _)))

/-- The incomplete accumulator of a valid numeral field takes no more
bits than the field's decoded value. -/
theorem numeral_prefix_space {w x : ℕ} (h : x < 2 ^ w) (j : ℕ) :
    (decode ((encode w x).take j)).size ≤ x.size := by
  have hc := decoded_prefix_le (encode w x) j
  rw [decode_encode h] at hc
  exact Nat.size_le_size hc

theorem payload_registers (F : Book D) :
    let M := (bookTape F).length
    (X.card*(d*width X.card)).size ≤ wordBits M ∧
    ∀ i : Fin l.length, ∀ s : Side, ((F.row i s).length*referenceWidth B).size ≤ wordBits M := by
  dsimp only
  let M := (bookTape F).length
  have H := tape_length B X.card (coords D) (bookRows F)
  change M = _ at H
  have hm : X.card*(d*width X.card) ≤ M := by
    rw [H]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hspan := layout_span B X.card (coords D) (bookRows F)
  refine ⟨Nat.size_le_size (hm.trans (Nat.le_add_right ..)), ?_⟩
  intro i s
  let i' := Fin.cast (bookRows_length F).symm i
  have h := openSign_spec B X.card (coords D) (bookRows F) i' s (bookRows_sizes F)
  have hs := openSign_span hspan h
  simp only [span, List.length_append] at hs
  have hx : (references (referenceWidth B) (selected ((bookRows F).get i') s)).length ≤ M := by
    exact (Nat.le_add_right ..).trans ((Nat.le_add_left _ _).trans_eq hs)
  rw [references_length, select_book_row] at hx
  exact Nat.size_le_size (hx.trans (Nat.le_add_right ..))

/-- The simultaneous register layout allows five header words, two query
indices, a tape position and remaining field length, another skip length,
a numeral register, and scratch for the input offsets and arithmetic.
The read-only input is external to this allocation. -/
def workspaceBits (M : ℕ) := 20*wordBits M + 8

theorem workspace_logarithmic (M : ℕ) :
    workspaceBits M = 20*(M+2).size+8 := rfl

theorem returned_head_registers (F : Book D) :
    let M := (bookTape F).length
    (∀ r i a, readCell (bookTape F) r i = some a → a.forward.size ≤ wordBits M) ∧
    (∀ i s a, readSignLength (bookTape F) i s = some a → a.forward.size ≤ wordBits M) ∧
    (∀ i s j a, readRef (bookTape F) i s j = some a → a.forward.size ≤ wordBits M) := by
  have h := layout_span B X.card (coords D) (bookRows F)
  exact ⟨fun _ _ _ a => Nat.size_le_size ((readCell_bounded h a).trans (Nat.le_add_right ..)),
    fun _ _ _ a => Nat.size_le_size ((readLength_bounded h a).trans (Nat.le_add_right ..)),
    fun _ _ _ _ a => Nat.size_le_size ((readRef_bounded h a).trans (Nat.le_add_right ..))⟩

/-- The allocated record admits any bounded intermediate register values
in these lanes. The decoder recovers the words without the flags. -/
theorem pack_work_words {M : ℕ} (words : List ℕ) (flags : List Bool)
    (hn : words.length ≤ 20) (hf : flags.length ≤ 8)
    (hw : ∀ a ∈ words, a ≤ M+2) :
    (Grid.Scan.bitsOf (wordBits M) words).length + flags.length ≤ workspaceBits M ∧
      Grid.Scan.readWords (wordBits M) (Grid.Scan.bitsOf (wordBits M) words) words.length = words := by
  constructor
  · have H : (Grid.Scan.bitsOf (wordBits M) words).length = words.length * wordBits M := by
      unfold Grid.Scan.bitsOf
      rw [join_length_uniform, List.length_map]
      intro field h
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
      exact encode_length ..
    rw [H]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hn) hf
  · exact Grid.Scan.roundtrip _ _ (fun x hx => (hw x hx).trans_lt (Nat.lt_size_self (M+2)))

/-- The live query indices, parsed fields and returned reference fit the
same work-word bound as the intermediate cursor positions. -/
theorem reference_work_values (F : Book D) (i : Fin l.length) (s : Side)
    (j : Fin (F.row i s).length) (out : Access)
    (h : readRef (bookTape F) i.val s j.val = some out) :
    let M := (bookTape F).length
    ∀ x ∈ [B,l.length,d,X.card,width X.card,referenceWidth B,i.val,j.val,
          (F.row i s).length,out.value,out.forward], x ≤ M+2 := by
  dsimp only
  let M := (bookTape F).length
  have hb : B ≤ M := bookTape_bound F
  have hB : B ≤ M+2 := hb.trans (Nat.le_add_right ..)
  have hc : X.card ≤ B := D.listing.cells
  have ht : l.length ≤ B := D.listing.terms
  have hd : d ≤ B := by simpa using D.listing.dim
  have hw : width X.card ≤ M+2 := (header_registers F).2.2.trans (size_le_nat _)
  have hW : referenceWidth B ≤ M+2 := (header_registers F).2.1.trans (size_le_nat _)
  have hf := readRef_bounded (layout_span B X.card (coords D) (bookRows F)) h
  have H := book_ref F i s j
  rw [h] at H
  have hv : out.value = ((F.row i s).get j).val := Option.some.inj H
  have hval : out.value ≤ B := hv.trans_le (((F.row i s).get j).isLt.le.trans hc)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hB
  · exact ht.trans hB
  · exact hd.trans hB
  · exact hc.trans hB
  · exact hw
  · exact hW
  · exact i.isLt.le.trans (ht.trans hB)
  · exact j.isLt.le.trans ((F.length i s).trans hB)
  · exact (F.length i s).trans hB
  · exact hval.trans hB
  · exact hf.trans (Nat.le_add_right ..)

end Grid.BookTape
