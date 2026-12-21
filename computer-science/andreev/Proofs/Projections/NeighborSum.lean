import AffineTarget

namespace Andreev.Direct

open Andreev.Two Andreev.Two.Affine Finset

private theorem list_coefficients {F X J E : Type} [Field F] [Fintype X] [DecidableEq F]
    [Fintype J] [Fintype E] (x : X ↪ F) (p : J → Option F) (q : E → Option F)
    (l : List X) (reach : ∀ v ∈ l, (∃ j, p j = some (x v)) ∨ ∃ c, q c = some (x v)) :
    ∃ (w : J → F) (b : E → F), ∀ f : X → F,
      (∑ j, w j * siteValue (finiteSites x) f (p j)) +
      (∑ c, b c * siteValue (finiteSites x) f (q c)) = (l.map f).sum := by
  classical
  induction l with
  | nil => exact ⟨0, 0, fun f => by simp⟩
  | cons v l ih =>
    obtain ⟨w, b, hb⟩ := ih (fun y hy => reach y (List.mem_cons_of_mem _ hy))
    have at_site (f : X → F) : siteValue (finiteSites x) f (some (x v)) = f v :=
      siteValue_at (finiteSites x) f v
    rcases reach v (by simp) with ⟨j, hj⟩ | ⟨c, hc⟩
    · refine ⟨fun k => w k + if k = j then 1 else 0, b, fun f => ?_⟩
      simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
        sum_ite_eq', mem_univ, if_true, hj, at_site, List.map_cons, List.sum_cons]
      rw [add_right_comm, hb]
      exact add_comm _ _
    · refine ⟨w, fun k => b k + if k = c then 1 else 0, fun f => ?_⟩
      simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
        sum_ite_eq', mem_univ, if_true, hc, at_site, List.map_cons, List.sum_cons]
      rw [← add_assoc, hb]
      exact add_comm _ _

theorem neighbor_sum {F X J E : Type} [Field F] [Fintype X] [DecidableEq F] [Fintype J]
    [Fintype E] [DecidableEq X] (x : X ↪ F) (ξ : F) (r : J → Reflection F) (e : E → F)
    (read : X → List X)
    (reach : ∀ u v, v ∈ read u →
      (∃ j, (r j).act (some (x u)) = some (x v)) ∨ ∃ c, e c - ξ * x u = x v) :
    ∃ (w : X → J → F) (b : X → E → F), ∀ (f : X → F) (u : X),
      targetMap x (Function.Embedding.refl X) ξ r w e b f u = ((read u).map f).sum := by
  classical
  have coefficients (u : X) := list_coefficients x (fun j => (r j).act (some (x u)))
    (fun c => some (e c - ξ * x u)) (read u) (fun v hv => (reach u v hv).imp id
      (fun ⟨c, hc⟩ => ⟨c, congrArg some hc⟩))
  choose w b hw using coefficients
  refine ⟨w, b, fun f u => ?_⟩
  change targetMap x (Function.Embedding.refl X) ξ r w e b f
    ((Function.Embedding.refl X) u) = _
  rw [targetMap_active, neighbors_apply]
  exact hw u f

end Andreev.Direct

#print axioms Andreev.Direct.neighbor_sum
