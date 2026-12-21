import PointedOrders
import OrderTour
import TourRoot
import TourPolynomial

namespace Andreev.Cuts

open DG285.HCProjection
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {root : V}

noncomputable def journey (t : Tours root) (a : V) : Orders a := by
  let e := Classical.choose (tour_root t a).1
  refine ⟨e,?_⟩
  intro i hi
  dsimp only [e]
  rw [Classical.choose_spec (tour_root t a).1 i, hi]
  rfl

theorem journey_at (t : Tours root) (a : V) (i : Fin (Fintype.card V)) :
    (journey t a).val i = (t.val : V → V)^[i.val] a :=
  Classical.choose_spec (tour_root t a).1 i

theorem journey_inj (root a : V) : Function.Injective (fun t : Tours root => journey t a) := by
  intro t u eq
  change journey t a = journey u a at eq
  apply tour_equal t u a
  intro i
  rw [← journey_at, ← journey_at, eq]

theorem tours_card (root : V) :
    Fintype.card (Tours root) = (Fintype.card V - 1).factorial := by
  have surj : Function.Surjective (fun t : Tours root => journey t root) := by
    intro e
    obtain ⟨t,h⟩ := order_tour root e.val e.property
    refine ⟨t,Subtype.ext (Equiv.ext fun i => ?_)⟩
    exact (journey_at t root i).trans (h i)
  rw [Fintype.card_congr (Equiv.ofBijective _ ⟨journey_inj root root,surj⟩), orders_card]

theorem tour_support (root : V) (F : Type) [Field F] :
    (hamiltonianPolynomial root F).support.card = (Fintype.card V - 1).factorial := by
  rw [tour_polynomial, words_card _ _ (next_injective root), tours_card]

#print axioms journey_at
#print axioms journey_inj
#print axioms tours_card
#print axioms tour_support

end Andreev.Cuts
