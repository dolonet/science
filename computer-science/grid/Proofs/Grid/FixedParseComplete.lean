import Grid.FixedParseSides
import Grid.FixedParseBox

/-! The finite table parsers use the same canonical bit format and reject
the same input strings as the specifications. Plugging in either parser
gives closed finite code for both certificate dictionaries. -/
namespace Grid.FixedParse
open FiniteProgram FiniteProgram.Realized
open BudgetVerify

def rowIn (bits : Bits) : Option FixedCheck.RawBox := do
  let (budget,rows) ← readWord bits
  check ([exponent rows],budget,rows)

private theorem rowIn_code : Realized rowIn := by
  apply (readWord_code.casesOpt (const none)
    (check_code.comp (((exponent_code.comp snd.right).cons (const ([] : List ℕ))).pair snd))).congr
  intro bits
  unfold rowIn
  cases readWord bits with
  | none => rfl
  | some p => obtain ⟨ds,t⟩ := p; rfl

theorem rowIn_eq (bits : Bits) : rowIn bits = (readRow bits).map FixedCheck.data := by
  unfold rowIn readRow
  cases readWord bits with
  | none => rfl
  | some p =>
    obtain ⟨budget,rows⟩ := p
    exact check_eq ([exponent rows],budget,rows)

def rectRest (p : List ℕ × Bits) : Option FixedCheck.RawBox := do
  let (budget,rows) ← readWord p.2
  check (p.1,budget,rows)

private theorem rectRest_code : Realized rectRest := by
  apply ((readWord_code.comp snd).casesOpt (const none) (check_code.comp (fst.left.pair snd))).congr
  intro p
  unfold rectRest
  cases readWord p.2 with
  | none => rfl
  | some a => obtain ⟨ds,t⟩ := a; rfl

def rectIn (bits : Bits) : Option FixedCheck.RawBox := do
  let (ds,tail) ← readWord bits
  let p ← sides (Pipeline.little ds,tail)
  rectRest p

private theorem rectIn_code : Realized rectIn := by
  let f (z : Bits × (Bits × Bits)) := (sides (Pipeline.little z.2.1,z.2.2)).bind rectRest
  have hf : Realized f := by
    apply ((sides_code.comp (snd.left.little.pair snd.right)).casesOpt
      (const none) (rectRest_code.comp snd)).congr
    intro z
    dsimp only [f]
    cases sides (Pipeline.little z.2.1,z.2.2) <;> rfl
  apply (readWord_code.casesOpt (const none) hf).congr
  intro bits
  unfold rectIn
  cases readWord bits with
  | none => rfl
  | some p => obtain ⟨ds,t⟩ := p; rfl

theorem rectIn_eq (bits : Bits) : rectIn bits = (readRect bits).map FixedCheck.data := by
  unfold rectIn readRect
  cases readWord bits with
  | none => rfl
  | some p =>
    obtain ⟨ds,t⟩ := p
    simp only [Bind.bind,Option.some_bind,sides_eq]
    split
    · cases readSides (Pipeline.little ds) t with
      | none => rfl
      | some a =>
        obtain ⟨ss,u⟩ := a
        simp only [Option.some_bind,rectRest]
        cases readWord u with
        | none => rfl
        | some b =>
          obtain ⟨budget,rows⟩ := b
          exact check_eq (ss,budget,rows)
    · rfl

theorem reader_code (row : Bool) : Realized (FixedCheck.reader row) := by
  cases row
  · exact rectIn_code.congr rectIn_eq
  · exact rowIn_code.congr rowIn_eq

theorem verifier_code (row full : Bool) : Realized (FixedCheck.program row full) :=
  FixedCheck.program_code row full (reader_code row)

end Grid.FixedParse
