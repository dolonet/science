import PolePair

namespace Andreev.Two

open Finset Polynomial
variable {F X J : Type} [Field F] [Fintype X] [DecidableEq X]
  {x : X ↪ Option F} {r : J → Reflection F}

namespace SiteChart

variable (c : SiteChart x r)

theorem factor_degree (j : J) (y : X) : (c.factor j y).natDegree ≤ 1 := by
  unfold factor
  refine (natDegree_mul_C_le _ _).trans ((natDegree_sub_le _ _).trans ?_)
  exact max_le ((natDegree_C_mul_le _ _).trans (le_of_eq natDegree_X))
    (by simp)

private theorem pair_degree (u v : X → F) (i y : X) :
    (Lagrange.nodal (univ.erase i) u * Lagrange.nodal (univ.erase y) v).natDegree + 1 <
      2 * Fintype.card X := by
  have pos := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨i⟩)
  refine lt_of_le_of_lt (Nat.add_le_add_right natDegree_mul_le _) ?_
  simp only [Lagrange.natDegree_nodal,card_erase_of_mem (mem_univ _),card_univ]
  omega

theorem numerator_lt (j : J) (i y : X) :
    c.numerator j i y ∈ degreeLT F (2 * Fintype.card X) := by
  apply mem_degreeLT.mpr
  refine lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr ?_)
  exact lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add_left (c.factor_degree j y) _))
    (pair_degree _ _ _ _)

theorem sameNum_lt (i y : X) : c.sameNum i y ∈ degreeLT F (2 * Fintype.card X) := by
  apply mem_degreeLT.mpr
  refine lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr ?_)
  exact Nat.lt_of_succ_lt (pair_degree c.site c.site i y)

end SiteChart

#print axioms SiteChart.factor_degree
#print axioms SiteChart.numerator_lt
#print axioms SiteChart.sameNum_lt

end Andreev.Two
