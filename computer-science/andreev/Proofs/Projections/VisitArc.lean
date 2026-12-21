import RouteOrder

namespace Andreev.Direct

open Andreev.Cuts

theorem visit_next {M : ℕ} {root : Fin M} (t : Tours root) (i j : Fin M)
    (h : j.val = i.val + 1) :
    t.val (visitOrder t i) = visitOrder t j := by
  rw [visit_at, visit_at, h, ← Function.iterate_succ_apply' (f := (t.val : Fin M → Fin M))]

theorem visit_last {M : ℕ} {root : Fin M} (t : Tours root) (i : Fin M)
    (h : ¬ i.val + 1 < M) :
    t.val (visitOrder t i) = root := by
  have last : i.val.succ = M := by omega
  rw [visit_at, ← Function.iterate_succ_apply' (f := (t.val : Fin M → Fin M)), last]
  simpa only [Fintype.card_fin] using t.property.2

theorem visit_product {M : ℕ} {root : Fin M} (t : Tours root) {B : Type} [CommMonoid B]
    (g : Fin M → Fin M → B) :
    (∏ i : Fin M, g (visitOrder t i) (t.val (visitOrder t i))) =
      ∏ j : Fin M, g j (t.val j) :=
  (visitOrder t).prod_comp (fun j => g j (t.val j))

#print axioms Andreev.Direct.visit_next
#print axioms Andreev.Direct.visit_last
#print axioms Andreev.Direct.visit_product

end Andreev.Direct
