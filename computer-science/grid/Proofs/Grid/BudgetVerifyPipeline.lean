import Grid.BudgetVerifyRow
import Grid.BudgetVerifyRaw

/-! The exact printed lower reduction is accepted by the serialized upper
verifier precisely when the original bounded machine accepts. -/
namespace Grid.BudgetVerify
open Complexity.CookTableau
open Complexity (Image)
open Complexity.ThreeSAT (Formula)
open Complexity.Row (cells rowTable)
open MatchCost ThreeMatching

theorem printed_row_correct (n k : ℕ) (rows : List Bool) (hn : 0 < n) (ht : rows.length = 2^n)
    (f : Image n → Bool)
    (hr : ∀ r : Fin (2^n), rows.get (Fin.cast ht.symm r) = f (Tripartite.inputRow n r))
    (full : Bool) :
    Certificate.Dictionary (cells n) full (rowTable (fun y => f y = true)) k ↔
      ∃ cert, cert.length ≤ cap (printInstance (rows,k)).length ∧
        (verifyRow full (printInstance (rows,k)) cert).1 = true := by
  rw [← verifyRow_exact full, row_roundtrip rows k n hn ht]
  constructor
  · intro h
    exact ⟨rowBox n k rows hn ht,rfl,(row_dictionary n k rows hn ht f hr full).mpr h⟩
  · rintro ⟨x,hx,hy⟩
    injection hx with h
    subst x
    exact (row_dictionary n k rows hn ht f hr full).mp hy

theorem generated_verified {m k : ℕ} (F : Formula m k) (full : Bool) :
    Complexity.Targets.budgetYes F full ↔
      ∃ cert, cert.length ≤ cap (printInstance (generatedRowBits F,(generatedRow F).2.2)).length ∧
        (verifyRow full (printInstance (generatedRowBits F,(generatedRow F).2.2)) cert).1 = true := by
  let O := generatedRow F
  have hn : 0 < O.1 := by
    change 0 < (Tripartite.generated _ _ _).1+2
    omega
  have ht : (generatedRowBits F).length = 2^O.1 := by
    simp only [generatedRowBits,List.length_map,List.length_finRange,O]
  have hr (r : Fin (2^O.1)) :
      (generatedRowBits F).get (Fin.cast ht.symm r) = O.2.1 (Tripartite.inputRow O.1 r) := by
    have hh := Complexity.Targets.table_read F r
    rw [List.get?_eq_get (show r.val < (generatedRowBits F).length by rw [ht]; exact r.isLt)] at hh
    exact Option.some.inj hh
  exact printed_row_correct O.1 O.2.2 _ hn ht O.2.1 hr full

theorem printed_stream_verified (C : ClauseStream) (full : Bool) (outcome : Option (List Bool))
    (h : outcome = (printed (Pipeline.transmit C)).1) :
    Complexity.Targets.budgetYes (Pipeline.parsed C) full ↔
      ∃ out cert, outcome = some out ∧ cert.length ≤ cap out.length ∧
        (verifyRow full out cert).1 = true := by
  let F := Pipeline.parsed C
  let bits := printInstance (generatedRowBits F,(generatedRow F).2.2)
  have he : outcome = some bits := h.trans (Pipeline.printed_stream C).1
  apply (generated_verified F full).trans
  constructor
  · rintro ⟨cert,hl,hc⟩
    exact ⟨bits,cert,he,hl,hc⟩
  · rintro ⟨out,cert,ho,hl,hc⟩
    rw [he] at ho
    injection ho with ho
    subst out
    exact ⟨cert,hl,hc⟩

theorem pipeline_verified (P : ListedMachine q a) (zero one : Fin a) (input : List Bool)
    (T : ℕ) (full : Bool) :
    (∃ s ≤ T, P.toMachine.acceptsAt (inputSymbols zero one input) s) ↔
      ∃ out cert, (Pipeline.scanPipeline P zero one input T).value = some out ∧
        cert.length ≤ cap out.length ∧ (verifyRow full out cert).1 = true :=
  (Pipeline.scanPipeline_yes P zero one input T full).trans
    (printed_stream_verified (emit P zero one input T) full _
      (Pipeline.scanPipeline_value P zero one input T))

end Grid.BudgetVerify
