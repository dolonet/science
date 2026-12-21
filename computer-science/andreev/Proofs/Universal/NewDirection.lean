import DirectionEval
import ClearedNe
import FreshOrbit

namespace Andreev.Subfield

open Function Finset Polynomial
open scoped BigOperators

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} (q : Extension F K r)

theorem Extension.new_direction (x : V → K) (hx : Injective x)
    (fix : ∀ i, q.σ (x i) = x i) (pos : 1 ≤ Fintype.card V)
    (fit : r * Fintype.card V ^ 2 ≤ Fintype.card F)
    (used : Finset K) (bound : used.card ≤ r * Fintype.card V ^ 2 - r)
    (d : V × V → K) (hd : d ≠ 0) :
    ∃ w : K, q.Full w ∧ w ∉ used ∧
      (∑ j : V, ∑ i : V, d (i,j) * direction x w (q.σ w) (i,j)) ≠ 0 := by
  classical
  have room : Fintype.card V ≤ Fintype.card F := calc
    _ ≤ Fintype.card V ^ 2 := by
      simpa only [pow_two, one_mul] using Nat.mul_le_mul_right (Fintype.card V) pos
    _ ≤ r * Fintype.card V ^ 2 :=
      Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide : 0 < 2) q.length)
    _ ≤ _ := fit
  obtain ⟨w,full,free,ne⟩ := q.fresh pos fit used bound _
    (cleared_ne hx hd Fintype.card_pos room) (cleared_degree x d _)
  refine ⟨w,full,free,fun e => ne ?_⟩
  rw [q.direction_eval x fix d full, e, mul_zero]

#print axioms Extension.new_direction

end Andreev.Subfield
