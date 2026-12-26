import Grid.BookTapeSpan

/-! Public bit readers on a well-formed explicit screen and Book. Query
addresses refer to occurrences in the raw input, including repetitions. -/
namespace Grid.BookTape
open Grid.ScanDigits
open Grid.Physical Grid.Succinct Grid.SuccinctCost
open Grid.Scan (Tape Side)

variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Fin d → ℤ)} {l : List (Raw (Fin d) B)} {D : Tape X l}

theorem fresh_book_layout (F : Book D) :
    (readLayout (bookTape F)).1 = ⟨B,l.length,d,X.card,width X.card⟩ := by
  rw [bookTape, readLayout_spec, bookRows_length]

theorem book_cell (hn : ∀ i, 1 ≤ n i) {E : Tape (screen n) l} (F : Book E)
    (r : Fin (screen n).card) (i : Fin d) :
    (readCell (bookTape F) r.val i.val).map (fun v => (v.value : ℤ)) = some (coords E r i) := by
  have H := screen_coordinate_bound hn (E.cell r).property i
  rw [bookTape, readCell_spec B (screen n).card (coords E) (bookRows F) r i H]
  change some ((coords E r i).toNat : ℤ) = some (coords E r i)
  exact congrArg some (Int.toNat_of_nonneg (show 0 ≤ coords E r i from H.1))

theorem select_book_row (F : Book D) (i : Fin l.length) (s : Side) :
    selected ((bookRows F).get (Fin.cast (bookRows_length F).symm i)) s = F.row i s := by
  rw [bookRows_at]
  cases s <;> rfl

theorem book_sign_length (F : Book D) (i : Fin l.length) (s : Side) :
    (readSignLength (bookTape F) i.val s).map Access.value = some (F.row i s).length := by
  let i' := Fin.cast (bookRows_length F).symm i
  have h := openSign_spec B X.card (coords D) (bookRows F) i' s (bookRows_sizes F)
  have he : i'.val = i.val := rfl
  rw [he] at h
  rw [readSignLength, bookTape, h]
  simp [i', select_book_row]

private theorem get_same_index {α : Type} {a b : List α} (e : a = b)
    (i : Fin a.length) (j : Fin b.length) (h : i.val = j.val) :
    a.get i = b.get j := by
  subst b
  exact congrArg a.get (Fin.ext h)

theorem book_ref (F : Book D) (i : Fin l.length) (s : Side) (j : Fin (F.row i s).length) :
    (readRef (bookTape F) i.val s j.val).map Access.value = some ((F.row i s).get j).val := by
  let i' := Fin.cast (bookRows_length F).symm i
  have hrow := select_book_row F i s
  let j' := Fin.cast (congrArg List.length hrow).symm j
  have h := readRef_spec B X.card (coords D) (bookRows F) i' s j'
    (bookRows_sizes F) D.listing.cells
  have hi : i'.val = i.val := rfl
  have hj : j'.val = j.val := rfl
  have hh := get_same_index hrow j' j hj
  rw [hi, hj] at h
  rw [bookTape, h]
  simp [hh]

theorem book_ref_point (F : Book D) (i : Fin l.length) (s : Side)
    (j : Fin (F.row i s).length) :
    have one : ((F.row i s).map (coords D)).length = (projected (l.get i) s).length :=
      congrArg List.length (F.correct i s)
    coords D ((F.row i s).get j) =
      (projected (l.get i) s).get
        (Fin.cast ((List.length_map _ _).symm.trans one) j) := by
  let a := (F.row i s).map (coords D)
  let k : Fin a.length := ⟨j.val,by simpa only [a,List.length_map] using j.isLt⟩
  have e : a = projected (l.get i) s := F.correct i s
  have h : a.get k = coords D ((F.row i s).get j) := List.get_map (coords D)
  exact h.symm.trans (get_same_index e k _ rfl)

theorem book_cell_absent (F : Book D) (r i : ℕ) (h : X.card ≤ r ∨ d ≤ i) :
    readCell (bookTape F) r i = none := by
  unfold readCell bookTape
  rw [readLayout_spec]
  dsimp only
  exact if_neg (by omega)

theorem book_row_absent (F : Book D) (i : ℕ) (s : Side) (h : l.length ≤ i) :
    readSignLength (bookTape F) i s = none ∧
      ∀ j, readRef (bookTape F) i s j = none := by
  have hf : openSign (bookTape F) i s = none := by
    unfold openSign bookTape
    rw [readLayout_spec]
    dsimp only
    rw [if_neg (by have := bookRows_length F; omega)]
  simp [readSignLength, readRef, hf]

theorem book_tape_movements (F : Book D) :
    (∀ r i a, readCell (bookTape F) r i = some a → a.moves ≤ 2*(bookTape F).length) ∧
    (∀ i s a, readSignLength (bookTape F) i s = some a → a.moves ≤ 2*(bookTape F).length) ∧
    (∀ i s j a, readRef (bookTape F) i s j = some a → a.moves ≤ 2*(bookTape F).length) := by
  have h := layout_span B X.card (coords D) (bookRows F)
  exact ⟨fun _ _ _ a => Nat.mul_le_mul_left 2 (readCell_bounded h a),
    fun _ _ _ a => Nat.mul_le_mul_left 2 (readLength_bounded h a),
    fun _ _ _ _ a => Nat.mul_le_mul_left 2 (readRef_bounded h a)⟩

end Grid.BookTape
