import EntrySum

namespace Andreev.Two

open Finset
variable {F X J : Type} [Field F] [Fintype X] [Fintype J] [DecidableEq F]

def siteValue (x : X ↪ Option F) (a : X → F) (z : Option F) : F :=
  ∑ y, if z = x y then a y else 0

theorem siteValue_at (x : X ↪ Option F) (a : X → F) (i : X) :
    siteValue x a (x i) = a i := by
  refine (sum_eq_single i ?_ ?_).trans (if_pos rfl)
  · intro j _ h
    exact if_neg (fun e => h (x.injective e.symm))
  · simp

theorem siteValue_off (x : X ↪ Option F) (a : X → F) {z : Option F} (h : ∀ i, z ≠ x i) :
    siteValue x a z = 0 := sum_eq_zero fun i _ => if_neg (h i)

variable (x : X ↪ Option F) (r : J → Reflection F) (w : X → J → F)

noncomputable def target (i y : X) : F :=
  ∑ j, if (r j).act (x i) = x y then w i j else 0

noncomputable def neighbors : (X → F) →ₗ[F] (X → F) where
  toFun a i := ∑ y, target x r w i y * a y
  map_add' a b := by
    funext i
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c a := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem neighbors_apply (a : X → F) (i : X) :
    neighbors x r w a i = ∑ j, w i j * siteValue x a ((r j).act (x i)) := by
  change ∑ y, target x r w i y * a y = _
  simp only [target,sum_mul,ite_mul,zero_mul,siteValue,mul_sum,mul_ite,mul_zero]
  exact sum_comm

theorem neighbors_vanish (i : X) (h : ∀ j, w i j = 0) (a : X → F) :
    neighbors x r w a i = 0 := by
  simp [neighbors_apply,h]

#print axioms siteValue_at
#print axioms siteValue_off
#print axioms neighbors
#print axioms neighbors_apply
#print axioms neighbors_vanish

end Andreev.Two
