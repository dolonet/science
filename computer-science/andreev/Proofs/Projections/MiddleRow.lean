import AffineFamily

namespace Andreev.Two.Affine

open Finset

variable {F X U J E : Type} [Field F] [Fintype X] [DecidableEq F]
  [Fintype U] [Fintype J] [Fintype E] [DecidableEq X]

theorem middle_row (x : X ↪ F) (a : U ↪ X) (ξ : F) (hξ : ξ ≠ 0) (h : Separate x ξ)
    (r : J → Reflection F) (w : X → J → F) (e : E → F) (b : U → E → F)
    (v : AllSites X U → F) (u : U) :
    extended x a ξ hξ h r w e b v (.inr (.inl u)) = v (.inr (.inr u)) := by
  rw [extended, neighbors_apply]
  simp only [Family, Fintype.sum_sum_type, weights, zero_mul, sum_const_zero, zero_add, add_zero]
  rw [sum_eq_single (true, mark x ξ (a u))]
  · rw [if_pos rfl, one_mul]
    have hm : mu x ξ (a u) ≠ 0 := mu_ne (x := x) hξ (a u)
    have hx : x (a u) ≠ 0 := site_ne h (a u)
    have hact :
        (maps r ξ hξ e (.inr (.inl (true, mark x ξ (a u))))).act
          (allSites x a ξ hξ h (.inr (.inl u))) =
        allSites x a ξ hξ h (.inr (.inr u)) := by
      change (reciprocal _ (factor_ne ξ hξ _)).act (some (mu x ξ (a u) / x (a u))) =
        some (ξ * x (a u))
      rw [reciprocal_act _ _ _ (div_ne_zero hm hx)]
      congr 1
      rw [show factor ξ (true, mark x ξ (a u)) = ξ * mu x ξ (a u) by
        exact congrArg (ξ * ·) (marked x ξ (a u))]
      rw [div_div_eq_mul_div, mul_right_comm ξ, mul_div_cancel_right₀ _ hm]
    rw [hact, siteValue_at]
  · intro p _ hp
    rw [if_neg hp, zero_mul]
  · simp

theorem last_row (x : X ↪ F) (a : U ↪ X) (ξ : F) (hξ : ξ ≠ 0) (h : Separate x ξ)
    (r : J → Reflection F) (w : X → J → F) (e : E → F) (b : U → E → F)
    (v : AllSites X U → F) (u : U) :
    extended x a ξ hξ h r w e b v (.inr (.inr u)) = added x a ξ e b (visible v) u := by
  rw [extended, neighbors_apply]
  simp only [Family, Fintype.sum_sum_type, weights, zero_mul, sum_const_zero, zero_add, added]
  refine sum_congr rfl fun k _ => ?_
  rw [← keep_eq x a ξ hξ h _ _ v]
  change keep x (some (e k - ξ * x (a u))) (b u k) *
    siteValue (allSites x a ξ hξ h) v ((slide (e k)).act (some (ξ * x (a u)))) = _
  by_cases hk : e k - ξ * x (a u) = ξ * x (a u)
  · have off : ¬ ∃ i, some (e k - ξ * x (a u)) = some (x i) := by
      rintro ⟨i, hi⟩
      have sep : x i ≠ ξ * x (a u) := by
        simpa using h 0 1 (by decide) (by decide) i (a u)
      exact sep ((Option.some.inj hi).symm.trans hk)
    have hkeep : keep x (some (e k - ξ * x (a u))) (b u k) = 0 := if_neg off
    rw [hkeep, zero_mul, zero_mul]
  · rw [slide_act _ _ hk]

end Andreev.Two.Affine

#print axioms Andreev.Two.Affine.middle_row
#print axioms Andreev.Two.Affine.last_row
