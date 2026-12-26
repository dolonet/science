import Grid.FixedMatchingProgram

/-! Exact ordered enumeration. A candidate is retained once for each
accepted generated triple, in the order used by the table constructor. -/
namespace Grid.FixedMatching
open MatchCost FiniteProgram FiniteProgram.Realized
variable {α β : Type} [Data α] [Data β]

open BudgetRun ThreeMatching

theorem test_eq (cs : List RawClause) (p : Triple (ThreeMatching.width (inputFormula cs))) :
    test cs (FixedBudget.eraseTriple p) =
      trial (inputFormula cs) _ (compact_occurrences (inputFormula cs)) p := by
  let F := inputFormula cs
  let U := (compact (occurrences F)).1
  have hU := compact_occurrences F
  have hh (j : Fin cs.length) : cs.get? j.val = some (Pipeline.eraseClause (F j)) := by
    rw [List.get?_eq_get j.isLt]; rfl
  have hs (i : Fin (ThreeMatching.width F)) :
      side (ids cs) cs.length (ports cs) i.val =
        mark (eraseSide F ((sideEquiv F).symm i)) := by
    rw [ids_eq,ports_eq]
    simpa only [Equiv.apply_symm_apply] using side_exact F U hU ((sideEquiv F).symm i)
  have ht (i : Fin (ThreeMatching.width F)) :
      token (ids cs) cs.length i.val = eraseToken F ((tokenEquiv F).symm i) := by
    rw [ids_eq]
    simpa only [Equiv.apply_symm_apply] using token_exact F U hU ((tokenEquiv F).symm i)
  apply Bool.eq_iff_iff.mpr
  simp only [test,FixedBudget.eraseTriple,hs,ht,accept_eq,trial,decide_eq_true_eq,unpackSide_eq,unpackToken_eq]
  exact erasedAllowed F cs hh _ _ _

def generate (n : ℕ) : List Label :=
  (List.range n).product ((List.range n).product (List.range n))

theorem generated (n : ℕ) :
    generate n = (candidates n).map FixedBudget.eraseTriple := by
  rw [generate,← List.map_coe_finRange]
  simp only [List.product,candidates,List.map_bind,List.bind_map,List.map_map,Function.comp_def,
    FixedBudget.eraseTriple]

def engine (cs : List RawClause) : FixedBudget.Input :=
  let n := 2*ports cs
  (n,(generate n).filter (test cs))

theorem engine_code : Realized engine := by
  have hn := (Bounded.const 2).mul (ports_code (Realized.ident (α := List RawClause)))
  exact hn.val.pair ((hn.range.product (hn.range.product hn.range)).filter (test_code fst snd))

theorem engine_exact (cs : List RawClause) :
    engine cs = FixedBudget.wire (accepted (inputFormula cs)) := by
  rw [engine,ports_eq]
  let F := inputFormula cs
  change (ThreeMatching.width F, (generate (ThreeMatching.width F)).filter (test cs)) = _
  rw [generated,FixedBudget.wire,accepted]
  apply congrArg (Prod.mk _)
  generalize candidates (ThreeMatching.width F) = l
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons,List.filter_cons,test_eq]
    split <;> simp only [List.map_cons,ih]

end Grid.FixedMatching
