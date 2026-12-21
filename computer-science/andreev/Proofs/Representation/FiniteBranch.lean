import WordCompare
import WordCases

namespace Andreev.Bit

variable {I : Type*} {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  {x : I → List A} {y : I → List B}

/-- Select a computation using one symbol from a fixed finite alphabet.
Each computation need only satisfy its specification on the selected inputs. -/
theorem WordTime.finiteCases {s : I → S}
    (test : WordTime x (fun i => [s i]))
    (branch : ∀ a : S, WordTime (fun j : {i // s i = a} => x j.val) (fun j => y j.val)) :
    WordTime x y := by
  classical
  have restrict (t : Finset S) :
      WordTime (fun j : {i // s i ∈ t} => x j.val) (fun j => y j.val) := by
    induction t using Finset.induction_on with
    | empty =>
      exact (WordTime.fixed _ []).congr (fun _ => rfl)
        (fun j => (Finset.not_mem_empty _ j.property).elim)
    | @insert a t _ ih =>
      let J := {i // s i ∈ insert a t}
      have eqTest : WordTime (fun j : J => x j.val)
          (fun j => [decide (s j.val = a)]) :=
        (test.reindex Subtype.val).trans (WordTime.symbol _ (fun b => [decide (b = a)]))
      refine eqTest.cases ?_ ?_
      · exact (branch a).reindex
          (fun j : {j : J // decide (s j.val = a) = true} =>
            ⟨j.val.val, of_decide_eq_true j.property⟩)
      · exact ih.reindex (fun j : {j : J // decide (s j.val = a) = false} =>
          ⟨j.val.val, (Finset.mem_insert.mp j.val.property).resolve_left
            (of_decide_eq_false j.property)⟩)
  exact (restrict Finset.univ).reindex (fun i => ⟨i, Finset.mem_univ _⟩)

/-- Collect the results of finitely many symbol computations into one
function symbol. The intermediate functions are defined only on the
coordinates already computed. -/
theorem WordTime.assemble [DecidableEq S] {v : I → S → B}
    (h : ∀ a, WordTime x (fun i => [v i a])) : WordTime x (fun i => [v i]) := by
  have restrict (t : Finset S) :
      WordTime x (fun i => [fun a : {a // a ∈ t} => v i a.val]) := by
    induction t using Finset.induction_on with
    | empty =>
      let f : {a // a ∈ (∅ : Finset S)} → B :=
        fun a => (Finset.not_mem_empty _ a.property).elim
      refine (WordTime.fixed x [f]).congr (fun _ => rfl) ?_
      intro i
      congr
      funext a
      exact (Finset.not_mem_empty _ a.property).elim
    | @insert a t _ ih =>
      let extend (b : B) (f : {c // c ∈ t} → B) (c : {c // c ∈ insert a t}) : B :=
        if e : c.val = a then b else
          f ⟨c.val, (Finset.mem_insert.mp c.property).resolve_left e⟩
      refine ((h a).two ih extend).congr (fun _ => rfl) ?_
      intro i
      congr
      funext c
      by_cases e : c.val = a
      · simp [extend, e]
      · simp [extend, e]
  exact (restrict Finset.univ).trans
    (WordTime.symbol _ (fun f => [fun a => f ⟨a, Finset.mem_univ a⟩]))

#print axioms WordTime.finiteCases
#print axioms WordTime.assemble

end Andreev.Bit
