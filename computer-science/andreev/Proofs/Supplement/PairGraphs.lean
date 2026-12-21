import WordMonomials

namespace Andreev.PairLists

open Andreev.Projection Andreev.Cuts

attribute [local instance] boundedPolynomialFintype

/-- All full-length graphs give different monomials up to degree q - 1. -/
theorem graph_count (K R : Type) [Field K] [Fintype K] [Field R]
    (k : ℕ) (hk : k < Fintype.card K) :
    (nisanWigderson K R k).support.card = Fintype.card K ^ (k+1) := by
  classical
  have count := words_card R (fun p : BoundedPolynomial K k => p.val.eval)
    (boundedPolynomial_eval_injective k hk)
  rw [Fintype.card_congr (boundedPolynomialEquiv (E := K) k), Fintype.card_fun,
    Fintype.card_fin] at count
  exact count

#print axioms graph_count

end Andreev.PairLists
