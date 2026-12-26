import Grid.LanguageBudget

/-! Even no-instances of the lower reduction parse. The ordinary
dimension and side header is computed from the actual row output
and does not require the source formula. -/
namespace Grid.Languages
open Complexity.CookTableau BudgetRun
open TimeCircuit (clock)
variable {q a : ℕ} {L : Language}

open BudgetVerify MatchCost ThreeMatching Pipeline Binary

theorem printed_valid (C : ClauseStream) (xs : List Bool)
    (h : some xs = (printed (transmit C)).1) : ∃ b, readRow xs = some b := by
  let F := parsed C
  have he := Option.some.inj (h.trans (printed_stream C).1)
  have hn : 0 < (generatedRow F).1 := by
    change 0 < (Tripartite.generated _ _ _).1+2
    omega
  have ht : (generatedRowBits F).length = 2^(generatedRow F).1 := by
    simp only [generatedRowBits,List.length_map,List.length_finRange]
  rw [he]
  exact ⟨_,row_roundtrip _ _ _ hn ht⟩

theorem row_format (S : Source q a L) (x : List Bool) :
    ∃ b, readRow (smallRow S x).value = some b := by
  let C := emit S.machine S.zero S.one x (S.time x)
  apply printed_valid C
  have e₁ := compileBudgetRows_value S.machine S.zero S.one x (S.time x)
  have e₂ := compileBitMatching_value S.machine S.zero S.one x (S.time x)
  have e₃ := scanPipeline_value S.machine S.zero S.one x (S.time x)
  exact e₁.trans (e₂.trans e₃)

def addSides (bits : List Bool) : List Bool :=
  match (rowMeter bits).1 with
  | none => []
  | some b => field (checkedDigits 1) ++
      (field (checkedDigits (binaryWidth b.rows.length-1)) ++ bits)

theorem prefix_correct {bits : List Bool} {b : Box} (h : readRow bits = some b) :
    readRect (addSides bits) = some b ∧ b.sides.length = 1 ∧
      (addSides bits).length ≤ 3*bits.length+6 := by
  obtain ⟨hd,hb,hk⟩ := readRow_exact h
  have he : addSides bits = word 1 ++ (word (b.rows.length.size-1) ++ bits) := by
    simp only [addSides,rowMeter_value,h,checkedDigits_eq,binaryWidth_eq,word]
  refine ⟨?_,by rw [hd]; rfl,?_⟩
  · have hh : addSides bits = printRect b.sides (little b.budget) b.rows := by
      rw [he,hb,printRect,hd]
      simp only [fields,List.cons_bind,List.nil_bind,List.append_nil,List.length_singleton]
      rfl
    rw [hh,rect_roundtrip _ _ _ b.positive b.total]
    cases b
    simp only [Option.some.injEq,Box.mk.injEq] at *
    exact ⟨trivial,hk.symm,trivial⟩
  · have hl := (readRow_dimensions h).2.2
    have hu := BookTape.size_le_nat b.rows.length
    have hw := BookTape.size_le_nat (b.rows.length.size-1)
    rw [he]
    simp only [List.length_append,word,field_length,budgetWord,List.length_map,List.length_finRange]
    have h₁ : Nat.size 1 = 1 := rfl
    omega

end Grid.Languages
