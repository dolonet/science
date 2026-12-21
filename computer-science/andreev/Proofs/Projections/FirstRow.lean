import AffineFamily

namespace Andreev.Two.Affine

open Finset

variable {F X U J E : Type} [Field F] [Fintype X] [DecidableEq F]
  [Fintype U] [Fintype J] [Fintype E] [DecidableEq X]

theorem first_row (x : X ↪ F) (a : U ↪ X) (ξ : F) (hξ : ξ ≠ 0) (h : Separate x ξ)
    (r : J → Reflection F) (w : X → J → F) (e : E → F) (b : U → E → F)
    (v : AllSites X U → F) (i : X) :
    extended x a ξ hξ h r w e b v (.inl i) =
      neighbors (finiteSites x) r w (visible v) i +
        ∑ u, if a u = i then v (.inr (.inl u)) else 0 := by
  classical
  have middle (u : U) :
      siteValue (allSites x a ξ hξ h) v
        ((maps r ξ hξ e (.inr (.inl (false, mark x ξ (a u))))).act
          (allSites x a ξ hξ h (.inl (a u)))) = v (.inr (.inl u)) := by
    change siteValue (allSites x a ξ hξ h) v
      ((reciprocal _ (factor_ne ξ hξ (false, mark x ξ (a u)))).act (some (x (a u)))) = _
    rw [reciprocal_act _ _ _ (site_ne h (a u))]
    simp only [factor, Bool.false_eq_true, if_false, one_mul, marked]
    exact siteValue_at (allSites x a ξ hξ h) v (.inr (.inl u))
  rw [extended, neighbors_apply, neighbors_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [weights, maps, zero_mul, sum_const_zero, add_zero]
  congr 1
  · exact sum_congr rfl fun j _ => keep_eq x a ξ hξ h _ _ v
  · simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    by_cases hui : a u = i
    · subst i
      simp only [true_and, if_true, ite_mul, one_mul, zero_mul]
      rw [Fintype.sum_ite_eq']
      exact middle u
    · simp [hui]

end Andreev.Two.Affine

#print axioms Andreev.Two.Affine.first_row
