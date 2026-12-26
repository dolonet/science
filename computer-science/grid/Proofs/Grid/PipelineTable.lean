import Grid.PipelineFormat
import Grid.TableauTargets

/-! Address bounds can shrink when variables do not occur. Allow the
assignment to have values at arbitrary natural addresses during transfer. -/
namespace Grid.Pipeline
open Complexity Complexity.ThreeSAT Complexity.CookTableau MatchCost ThreeMatching

def valAt (x : ℕ → Bool) (c : RawClause) :=
  x c.1.1 = c.1.2 ∨ x c.2.1.1 = c.2.1.2 ∨ x c.2.2.1 = c.2.2.2

def extend (x : Image n) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else false

theorem predicate (x : Image n) (c : Clause n) :
    valAt (extend x) (eraseClause c) ↔ satisfies x c := by
  simp [valAt,extend,eraseClause,eraseLit,satisfies,sat]

theorem raw_sat (cs : List RawClause) :
    Sat (inputFormula cs) ↔ ∃ x : ℕ → Bool, ∀ c ∈ cs, valAt x c := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨extend x,fun c hc => ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    exact (predicate x (inputFormula cs i)).mpr (hx i)
  · rintro ⟨x,hx⟩
    exact ⟨fun i => x i.val,fun i => hx _ (List.get_mem cs i.val i.isLt)⟩

def parsed (C : ClauseStream) := inputFormula (C.clauses.map eraseClause)

theorem parsed_sat (C : ClauseStream) : Sat (parsed C) ↔ Sat C.formula := by
  rw [parsed,raw_sat]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun i => x i.val,fun i => ?_⟩
    exact hx _ (List.mem_map.mpr ⟨_,List.get_mem C.clauses i.val i.isLt,rfl⟩)
  · rintro ⟨x,hx⟩
    refine ⟨extend x,fun c hc => ?_⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
    exact (predicate x _).mpr (hx i)

theorem printed_stream (C : ClauseStream) :
    (printed (transmit C)).1 = some (printInstance
      (generatedRowBits (parsed C),(generatedRow (parsed C)).2.2)) ∧
    (printed (transmit C)).2 ≤ totalCharge (2*(C.clauses.length*(3*(C.variableCount.size+2)))) := by
  constructor
  · simp only [printed,runMeter_exact (receive C),Option.map_some,parsed]
    rfl
  · rw [← transmit_length]
    exact serialized_time_bound _

def Output (C : ClauseStream) (p : Prop) :=
  let F := parsed C
  (printed (transmit C)).1 = some (printInstance (generatedRowBits F,(generatedRow F).2.2)) ∧
    (∀ full, p ↔ Targets.budgetYes F full) ∧
    (printed (transmit C)).2 ≤ totalCharge (2*(C.clauses.length*(3*(C.variableCount.size+2))))

theorem output_iff (C : ClauseStream) {p : Prop} (hp : Sat C.formula ↔ p) : Output C p := by
  refine ⟨(printed_stream C).1,?_,(printed_stream C).2⟩
  exact fun full => hp.symm.trans ((parsed_sat C).symm.trans
    (generated_row_search_reduction (parsed C) full))

theorem machine_to_table (P : ListedMachine q a) (zero one : Fin a) (input : List Bool) (T : ℕ) :
    Output (emit P zero one input T)
      (∃ s ≤ T, P.toMachine.acceptsAt (inputSymbols zero one input) s) :=
  output_iff _ (emit_correct P zero one input T)

end Grid.Pipeline
