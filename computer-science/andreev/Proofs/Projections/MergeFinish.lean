import MergeOrder
import WordOccurrence
import PairValues

namespace Andreev.Direct

theorem merge_finish {n : ℕ} (hn : 0 < n) {x y : ℕ → ℕ} {desc : Bool}
    (h : Bitonic (2*n) x)
    (left : SameBag n y (earlier desc n x)) (right : SameBag n (back n y) (later desc n x))
    (up : InOrder n desc y) (down : InOrder n desc (back n y)) :
    SameBag (2*n) y x ∧ InOrder (2*n) desc y := by
  refine ⟨pair_values n desc x y left right,join_order up down ?_⟩
  intro i j hi hj
  obtain ⟨a,ha,ea⟩ := bag_hit left i hi
  obtain ⟨b,hb,eb⟩ := bag_hit right j hj
  rw [ea,eb]
  exact (bitonic_children hn h desc).2.2 a b ha hb

#print axioms merge_finish

end Andreev.Direct
