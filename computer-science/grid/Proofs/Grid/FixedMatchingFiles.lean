import Grid.FixedMatchingEngine
import Grid.FixedDecisions

/-! Composition from uniform source machines to actual budget files.
Both the positive and the negative outputs have a valid row header. -/
namespace Grid.FixedMatching
open MatchCost FiniteProgram FiniteProgram.Realized
variable {α β : Type} [Data α] [Data β]

open Languages BudgetVerify Pipeline.Binary BudgetRun FixedCheck
variable {q a : ℕ} {L : Language}

theorem small_code (S : Source q a L) : Realized (fun x => (smallRow S x).value) := by
  apply (FixedBudget.print_code.comp (engine_code.comp (FixedCook.source_code S))).congr
  intro x
  have he := compileWordClauses_correct S.machine S.zero S.one x (S.time x)
  dsimp only at he
  rw [engine_exact,FixedBudget.print_matcher]
  simp only [smallRow,compileBudgetRows,bitMatchingRows_value,he.2,FixedCook.clauses]

theorem field_code {f : α → Bits} (hf : Realized f) :
    Realized (fun x => field (f x)) := by
  have hg : Realized (fun p : α × Bool => [false,p.2]) :=
    (const false).cons (snd.cons (const []))
  apply ((hf.bind hg).append (const [true,true])).congr
  intro x
  simp only [field,encodeTokens,List.append_bind,List.bind_map,MatchCost.Token.bits,List.bind,
    List.map_append,List.map_map,Function.comp_def,List.map_cons,List.map_nil,List.join_append,
    List.join_cons,List.join_nil,List.append_nil,List.append_assoc]

theorem add_code : Realized addSides := by
  have h : Realized (fun z : Bits × RawBox =>
      field (checkedDigits 1) ++ (field (checkedDigits (FixedParse.exponent z.2.2.2)) ++ z.1)) :=
    (const _).append ((field_code (FixedParse.exponent_code.comp snd.right.right).digits).append fst)
  apply ((FixedParse.reader_code true).casesOpt (const []) h).congr
  intro x
  simp only [addSides,rowMeter_value,reader,input,if_true]
  cases readRow x <;> rfl

theorem framed_code (S : Source q a L) : Realized (framed S) :=
  add_code.comp (small_code S)

theorem one_axis (S : Source q a L) (x : Bits) :
    (∃ b, readRect (framed S x) = some b ∧ b.sides.length = 1) ∧
    ∀ full, L x ↔ positiveBudget full (framed S x) := by
  obtain ⟨⟨b,hb,hs⟩,h⟩ := framed_correct S x
  have hh : positive (framed S x) = true := (positive_iff _).mpr ⟨b,hb,by omega⟩
  refine ⟨⟨b,hb,hs⟩,fun full => ?_⟩
  simpa only [positive_budget,hh,true_and] using h full

end Grid.FixedMatching
