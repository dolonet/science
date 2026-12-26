import Grid.FixedSignedBook
import Grid.FixedSignedExactRows
import Grid.LanguageComplement

/-! The direct finite printer emits the exact BookTape already used
by the negative recognition reduction. -/
namespace Grid.FixedSigned
open Complexity.Stream Complexity.CookTableau MatchCost ScanDigits

theorem numSide_exact {n : ℕ} (w : ℕ) (tag : Bool) (a : List (Fin n)) :
    numSide w tag (a.map Fin.val) = BookTape.sideBits w tag a := by
  simp only [numSide,BookTape.sideBits,List.length_map,BookTape.references,List.bind,List.map_map,Function.comp_def]

theorem numRow_exact {n : ℕ} (w : ℕ) (r : BookTape.RawRow n) :
    numRow w (eraseRow r) = BookTape.rowBits w r := by
  simp only [numRow,eraseRow,BookTape.rowBits,numSide_exact]

theorem directory_exact (n r : ℕ) :
    directory n r = BookTape.headers (RowBridge.printedBound n r) r 1 n (ScanDigits.width n) ++
      pointBits n (RowBridge.points n) := by
  rw [directory,RowBridge.directory_fields,← List.map_coe_finRange]
  simp only [List.bind,List.map_map,Function.comp_def]

theorem book_exact {n : ℕ} (r : List (BookTape.RawRow n)) :
    book n (r.map eraseRow) = BookTape.tape (RowBridge.printedBound n r.length) n (RowBridge.points n) r := by
  simp only [book,List.length_map,directory_exact,BookTape.tape,List.append_assoc,BookTape.rowTape,List.bind_map,
    Function.comp_def,numRow_exact,List.bind]
  simp only [List.map_map,Function.comp_def,numRow_exact]

theorem print_exact (C : ClauseStream) :
    let n := C.variableCount+C.clauses.length+3
    let r := RowBridge.rows n (recordsFormula C.formula)
    print C.variableCount (erasedClauses C) =
      BookTape.tape (RowBridge.printedBound n r.length) n (RowBridge.points n) r := by
  dsimp only
  rw [print,terms_exact]
  simp only [erasedClauses,List.length_map,book_exact]

theorem send_exact {q a : ℕ} {L : Languages.Language} (S : Languages.Source q a L) (x : List Bool) :
    let C := emit S.machine S.zero S.one x (S.time x)
    Languages.send S x = some (print C.variableCount (erasedClauses C)) := by
  let C := emit S.machine S.zero S.one x (S.time x)
  let n := C.variableCount+C.clauses.length+3
  let w := (C.variableCount+C.clauses.length+4).size+6
  have hn : n < 2^w := by
    have H := Nat.lt_size_self (C.variableCount+C.clauses.length+4)
    apply (Nat.lt_succ_self n).trans_le
    exact H.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  have hT := RowBridge.transcode n w (recordsFormula C.formula) hn (RowTransfer.formula_refs C.formula)
  rw [Languages.send,DirectoryReduction.signed,Pipeline.Binary.runSignedPackedSource_value,
    Pipeline.Binary.compileSignedInput_value]
  change RowBridge.bookBits (RowBridge.asSource (streamBits n w (recordsFormula C.formula))) =
    some (print C.variableCount (erasedClauses C))
  rw [hT,print_exact]

end Grid.FixedSigned
