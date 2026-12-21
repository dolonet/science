import DicksonInput
import Mathlib.Tactic.FinCases

namespace Andreev.SampleField

open Andreev.Dickson

theorem two_not_square : ¬ IsSquare (2 : ZMod 5) := by
  rintro ⟨x, hx⟩
  fin_cases x <;> revert hx <;> decide

/-- The anchor over the five-element field has a nonsquare discriminant.
Dividing by the square of the chosen signed difference gives one. -/
theorem five_anchor :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (e : ZMod 5 →+* E)
      (χ : Eˣ →* Multiplicative (ZMod 3)) (γ : Eˣ) (ν : E),
      Kernel χ ∧ γ^3 = 1 ∧ γ^5 = γ⁻¹ ∧ Multiplicative.toAdd (χ γ) = -1 ∧
      J γ = e (-1) ∧ ν = (γ : E) - ↑(γ⁻¹) ∧ ν ≠ 0 ∧
      (-1 : ZMod 5)^(2 : ℕ) - 4 = 2 ∧ ¬ IsSquare (2 : ZMod 5) ∧
      e 2 = ν^2 ∧ e 2 / ν^2 = 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨E, _, _, e, tw, χ, mode, ker, onto, _⟩ :=
    inside_field (ZMod 5) 5 (by decide)
  rw [ZMod.card] at mode onto
  have htw : tw = true := by
    rcases mode with ⟨_, h, _⟩ | ⟨h, _, _⟩
    · norm_num at h
    · exact h
  subst tw
  obtain ⟨u, hu, act⟩ := onto 1
  have hu6 : u^6 = 1 := (act_iff (by decide : 1 ≤ 5)).mp act
  let γ := u^2
  have hγ3 : γ^3 = 1 := by
    dsimp [γ]
    rwa [← pow_mul]
  have hγ5 : γ^5 = γ⁻¹ := by
    simpa [Act] using act.pow 2
  have hlabel : Multiplicative.toAdd (χ γ) = -1 := by
    rw [show γ = u * u by simp [γ, pow_two], map_mul]
    change Multiplicative.toAdd (χ u) + Multiplicative.toAdd (χ u) = -1
    rw [hu]
    decide
  have hγne : γ ≠ 1 := by
    intro h
    rw [h, map_one] at hlabel
    exact (by decide : (0 : ZMod 3) ≠ -1) hlabel
  have hx3 : (γ : E)^3 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun v : Eˣ => (v : E)) hγ3
  have hxne : (γ : E) ≠ 1 := fun h => hγne (Units.ext h)
  have hsum : (γ : E)^2 + (γ : E) + 1 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hxne)
    linear_combination hx3
  have hinv : (↑(γ⁻¹) : E) = (γ : E)^2 := by
    apply mul_left_cancel₀ γ.ne_zero
    rw [show (γ : E) * ↑(γ⁻¹) = 1 from γ.val_inv]
    linear_combination -hx3
  have hJ : J γ = e (-1) := by
    rw [J, hinv, map_neg, map_one]
    linear_combination hsum
  let ν := (γ : E) - ↑(γ⁻¹)
  have hdisc : (-1 : ZMod 5)^(2 : ℕ) - 4 = 2 := of_decide_eq_true rfl
  have hν2 : e 2 = ν^2 := by
    calc
      e 2 = e ((-1 : ZMod 5)^(2 : ℕ) - 4) := congrArg e hdisc.symm
      _ = ν^2 := by
        rw [map_sub, map_pow, map_ofNat, ← hJ]
        change ((γ : E) + ↑(γ⁻¹))^2 - 4 = ((γ : E) - ↑(γ⁻¹))^2
        linear_combination 4 * (show (γ : E) * ↑(γ⁻¹) = 1 from γ.val_inv)
  have hν : ν ≠ 0 := by
    intro hz
    rw [hz, zero_pow (Nat.succ_ne_zero 1)] at hν2
    exact (of_decide_eq_true rfl : (2 : ZMod 5) ≠ 0) (e.injective (hν2.trans e.map_zero.symm))
  exact ⟨E, inferInstance, inferInstance, e, χ, γ, ν, ker, hγ3, hγ5,
    hlabel, hJ, rfl, hν, hdisc, two_not_square, hν2,
    by rw [hν2, div_self (pow_ne_zero _ hν)]⟩

#print axioms Andreev.SampleField.two_not_square
#print axioms Andreev.SampleField.five_anchor

end Andreev.SampleField
