import CubicCharacter
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Andreev.Dickson

variable {E : Type*} [Field E]

def D (x : E) := x^3 - 3*x

def J (u : Eˣ) := (u : E) + ↑(u⁻¹)

theorem J_inv (u : Eˣ) : J u⁻¹ = J u := by simp [J,add_comm]

theorem J_eq {u v : Eˣ} : J u = J v ↔ u = v ∨ u = v⁻¹ := by
  constructor
  · intro h
    have hu : (u : E) * ↑(u⁻¹) = 1 := u.val_inv
    have hv : (v : E) * ↑(v⁻¹) = 1 := v.val_inv
    unfold J at h
    have pair : ((u : E) - v) * ((u : E) - ↑(v⁻¹)) = 0 := by
      linear_combination (u : E) * h - hu + hv
    exact (mul_eq_zero.mp pair).imp (fun e => Units.ext (sub_eq_zero.mp e))
      (fun e => Units.ext (sub_eq_zero.mp e))
  · rintro (rfl|rfl)
    · rfl
    · exact J_inv v

theorem D_J (u : Eˣ) : D (J u) = J (u^3) := by
  have h : (u : E) * ↑(u⁻¹) = 1 := u.val_inv
  simp only [D,J,← inv_pow, Units.val_pow_eq_pow_val]
  linear_combination 3 * ((u : E) + ↑(u⁻¹)) * h

theorem D_map {K : Type*} [Field K] (e : K →+* E) (x : K) : e (D x) = D (e x) := by
  simp [D]

#print axioms J_eq
#print axioms J_inv
#print axioms D_J
#print axioms D_map

end Andreev.Dickson
