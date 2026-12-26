import Grid.BookTapeSpace

/-! The coordinate comparator can read the framed tape directly. The suffix
containing term references remains on the input tape throughout the query. -/
namespace Grid.BookTape
open Grid.ScanDigits Grid.Physical Grid.Succinct Grid.SuccinctCost
open Grid.Scan (Tape)

theorem coordinate_suffix {d m : ℕ} (N : ℕ) (ps : Fin m → Point d) (suffix : List Bool)
    (r : Fin m) (i : Fin d) :
    coordinate N (pointBits N ps ++ suffix) r i = coordinate N (pointBits N ps) r i := by
  have h : offset N r i + width N ≤ (pointBits N ps).length := by
    simpa using offset_bound N r i
  have a := readAt_prefix (pointBits N ps) suffix 0 (offset N r i) (width N) h
  have b := readAt_prefix (pointBits N ps) [] 0 (offset N r i) (width N) h
  simp only [List.append_nil] at b
  exact a.trans b.symm

theorem compare_suffix {d m : ℕ} (N : ℕ) (ps : Fin m → Point d) (suffix : List Bool)
    (s t : List (SignedRow m)) :
    ScanDigits.compare (d := d) N (pointBits N ps ++ suffix) s t =
      ScanDigits.compare (d := d) N (pointBits N ps) s t := by
  have hf (i : Fin d) : foldStep (m := m) N (pointBits N ps ++ suffix) i =
      foldStep N (pointBits N ps) i := by
    funext acc a
    simp [foldStep, coordinate_suffix]
  have hs (i : Fin d) (terms : List (SignedRow m)) :
      sumRun N (pointBits N ps ++ suffix) i terms = sumRun N (pointBits N ps) i terms := by
    simp only [sumRun, hf]
  have ha (terms : List (SignedRow m)) (j : ℕ) (hj : j ≤ d) (acc : Comparison) :
      scanAxes N (pointBits N ps ++ suffix) terms j hj acc =
        scanAxes N (pointBits N ps) terms j hj acc := by
    induction j generalizing acc with
    | zero => rfl
    | succ j ih => rw [scanAxes, scanAxes, hs, ih]
  exact ha ..

/-- The scan counts head movement from the beginning of the coordinate
directory. Its caller may keep this origin after parsing the header. -/
def compareBookInput {d m : ℕ} (bits : List Bool) (s t : List (SignedRow m)) : Option Comparison :=
  let (h,c) := readLayout bits
  if h.dimension = d ∧ h.cells = m then
    some (ScanDigits.compare (d := d) h.cells c.unread s t)
  else
    none

variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Fin d → ℤ)} {l : List (Raw (Fin d) B)} {D : Tape X l}

theorem compareBookInput_spec (F : Book D) (s t : Addr X) :
    compareBookInput (d := d) (bookTape F) s t = some (testBits D s t) := by
  rw [compareBookInput, bookTape, readLayout_spec]
  simp [compare_suffix, testBits]

theorem compareBookInput_screen {E : Tape (screen n) l} (hn : ∀ i, 1 ≤ n i)
    (F : Book E) (s t : Addr (screen n)) :
    ((compareBookInput (d := d) (bookTape F) s t).map Comparison.equal = some true) ↔
      denote E s = denote E t := by
  rw [compareBookInput_spec]
  change some (testBits E s t).equal = some true ↔ denote E s = denote E t
  rw [Option.some.injEq, test_spec E hn]

end Grid.BookTape
