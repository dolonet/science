import Grid.FixedCookTableau

namespace Grid.FixedCook
open Complexity.CookTableau MatchCost FiniteProgram
open FiniteProgram.Realized
variable {α β : Type} [Data α] [Data β]
variable {q a r T B : ℕ}

open Pipeline

def flags (l : RawLiteral) (p q : ℕ) : List RawClause :=
  [Complexity.CookTableau.pair (opposite l) (q,true),
    Complexity.CookTableau.pair (p,false) (q,true),(l,(p,true),(q,false))]

def splitClause (n W j : ℕ) (c : List RawLiteral) : List RawClause :=
  let v := fun i => n+(i+(W+1)*j)
  [unit (v 0,false),unit (v c.length,true)] ++
    (List.range c.length).bind (fun i =>
      flags ((c.get? i).getD (0,false)) (v i) (v (i+1)))

def triples (n W : ℕ) (C : WideCNF ℕ) : List RawClause :=
  (List.range C.length).bind (fun j => splitClause n W j ((C.get? j).getD []))

variable {δ : Type} {n W : ℕ}
theorem flags_exact (e : δ ≃ Fin n) (C : WideCNF δ) (W : ℕ) (j : Fin C.length)
    (hj : (getClause C j).length ≤ W) :
    (expandClause C W j hj).map
      (fun z => eraseClause (renameTriple (number e C W) z)) =
    splitClause n W j.val ((getClause C j).map (renameLit (fun x => (e x).val))) := by
  rw [expandClause,List.map_append,splitClause]
  simp only [List.length_map]
  congr 1
  rw [← List.map_coe_finRange,List.map_bind,List.bind_map]
  congr 1; funext i
  simp only [Function.comp_apply,List.get?_map,List.get?_eq_get i.isLt]
  rfl

theorem triples_exact (e : δ ≃ Fin n) (C : WideCNF δ) (W : ℕ)
    (h : ∀ j, (getClause C j).length ≤ W) :
    (numberedStream e C W h).clauses.map eraseClause =
      triples n W (paint (fun x => (e x).val) C) := by
  simp only [numberedStream,triples,paint,List.length_map,List.map_map,expand]
  rw [← List.map_coe_finRange,List.map_bind,List.bind_map]
  congr 1; funext j
  simp only [Function.comp_apply,List.get?_map,List.get?_eq_get j.isLt]
  exact flags_exact e C W j (h j)

end Grid.FixedCook
