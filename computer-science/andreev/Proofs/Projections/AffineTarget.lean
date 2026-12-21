import AffineFamily

namespace Andreev.Two.Affine

open Finset

variable {F X U J E : Type} [Field F] [Fintype X] [DecidableEq F] [Fintype U]
  [Fintype J] [Fintype E] [DecidableEq X]

variable (x : X ↪ F) (a : U ↪ X) (ξ : F) (r : J → Reflection F) (w : X → J → F)
  (e : E → F) (b : U → E → F)

noncomputable def targetMap : (X → F) →ₗ[F] (X → F) where
  toFun f i := neighbors (finiteSites x) r w f i +
    ∑ u, if a u = i then added x a ξ e b f u else 0
  map_add' f g := by
    funext i
    simp only [map_add,Pi.add_apply,added,siteValue,ite_add_zero,mul_add,sum_add_distrib]
    rw [add_add_add_comm]
  map_smul' t f := by
    funext i
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,added,siteValue,mul_add,
      mul_sum,mul_ite,mul_zero]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    split
    · exact sum_congr rfl fun k _ => sum_congr rfl fun y _ => by
        split <;> ring
    · rfl

theorem targetMap_apply (f : X → F) (i : X) :
    targetMap x a ξ r w e b f i = neighbors (finiteSites x) r w f i +
      ∑ u, if a u = i then added x a ξ e b f u else 0 := rfl

theorem targetMap_inactive (f : X → F) (i : X) (off : ∀ u, a u ≠ i) :
    targetMap x a ξ r w e b f i = neighbors (finiteSites x) r w f i := by
  simp [targetMap_apply,off]

theorem targetMap_active (f : X → F) (u : U) :
    targetMap x a ξ r w e b f (a u) = neighbors (finiteSites x) r w f (a u) +
      added x a ξ e b f u := by
  rw [targetMap_apply]
  congr 1
  rw [sum_eq_single u]
  · exact if_pos rfl
  · exact fun v _ hv => if_neg (fun eq => hv (a.injective eq))
  · simp

end Andreev.Two.Affine

#print axioms Andreev.Two.Affine.targetMap_apply
#print axioms Andreev.Two.Affine.targetMap_inactive
#print axioms Andreev.Two.Affine.targetMap_active
