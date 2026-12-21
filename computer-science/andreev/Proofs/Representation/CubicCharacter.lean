import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.IntegralDomain

namespace Andreev.PowerTest

variable {E : Type*} [Field E] [Fintype E]

/-- A cubic character on the units of a finite field, obtained by composing a
cyclic-group equivalence with reduction modulo three. -/
theorem exists_cubic_character (hdiv : 3 ∣ Fintype.card E - 1) :
    ∃ χ : Eˣ →* Multiplicative (ZMod 3),
      (∀ u : Eˣ, χ u = 1 ↔ ∃ v : Eˣ, u = v ^ 3) ∧
      Function.Surjective (fun u => Multiplicative.toAdd (χ u)) := by
  classical
  let N := Nat.card Eˣ
  haveI : NeZero N := ⟨by
    change Nat.card Eˣ ≠ 0
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_ne_zero⟩
  have hN : 3 ∣ N := by
    change 3 ∣ Nat.card Eˣ
    rwa [Nat.card_eq_fintype_card, Fintype.card_units]
  let e : Eˣ ≃* Multiplicative (ZMod N) :=
    (zmodCyclicMulEquiv (inferInstance : IsCyclic Eˣ)).symm
  let ρ : ZMod N →+* ZMod 3 := ZMod.castHom hN (ZMod 3)
  let χ : Eˣ →* Multiplicative (ZMod 3) :=
    (AddMonoidHom.toMultiplicative ρ.toAddMonoidHom).comp e.toMonoidHom
  have hχ (u : Eˣ) : Multiplicative.toAdd (χ u) = ρ (Multiplicative.toAdd (e u)) := rfl
  refine ⟨χ, ?_, ?_⟩
  · intro u
    constructor
    · intro hu
      let z := Multiplicative.toAdd (e u)
      have hz : ρ z = 0 := (hχ u).symm.trans (congrArg Multiplicative.toAdd hu)
      have hzVal : (z.val : ZMod 3) = 0 := by
        rwa [← map_natCast ρ z.val, ZMod.natCast_zmod_val]
      obtain ⟨k, hk⟩ := (ZMod.natCast_zmod_eq_zero_iff_dvd z.val 3).mp hzVal
      let v := e.symm (Multiplicative.ofAdd (k : ZMod N))
      refine ⟨v, e.injective (Multiplicative.toAdd.injective ?_)⟩
      change z = Multiplicative.toAdd (e (v ^ 3))
      rw [map_pow, toAdd_pow, nsmul_eq_mul]
      change z = (3 : ZMod N) * Multiplicative.toAdd (e (e.symm (Multiplicative.ofAdd (k : ZMod N))))
      rw [e.apply_symm_apply]
      change z = ((3 : ℕ) : ZMod N) * (k : ZMod N)
      rw [← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
    · rintro ⟨v, rfl⟩
      apply Multiplicative.toAdd.injective
      rw [map_pow, toAdd_pow, nsmul_eq_mul]
      change ((3 : ℕ) : ZMod 3) * Multiplicative.toAdd (χ v) = 0
      rw [ZMod.natCast_self, zero_mul]
  · intro j
    refine ⟨e.symm (Multiplicative.ofAdd (j.val : ZMod N)), ?_⟩
    change Multiplicative.toAdd (χ (e.symm (Multiplicative.ofAdd (j.val : ZMod N)))) = j
    rw [hχ, e.apply_symm_apply]
    change ρ (j.val : ZMod N) = j
    rw [map_natCast, ZMod.natCast_zmod_val]

/-- The cubic character is onto on the units satisfying the split relation. -/
theorem exists_split_cubic_character {q : ℕ} (hQ : Fintype.card E = q) (hq : q % 3 = 1) :
    ∃ χ : Eˣ →* Multiplicative (ZMod 3),
      (∀ u : Eˣ, χ u = 1 ↔ ∃ v : Eˣ, u = v ^ 3) ∧
      ∀ j : ZMod 3, ∃ u : Eˣ, Multiplicative.toAdd (χ u) = j ∧ u ^ q = u := by
  have hdiv : 3 ∣ Fintype.card E - 1 := by rw [hQ]; omega
  obtain ⟨χ, hχ, hsurj⟩ := exists_cubic_character hdiv
  refine ⟨χ, hχ, fun j => ?_⟩
  obtain ⟨u, hu⟩ := hsurj j
  refine ⟨u, hu, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, ← hQ, FiniteField.pow_card]

private theorem square_sub_one_factor (q : ℕ) : q ^ 2 - 1 = (q - 1) * (q + 1) := by
  rw [Nat.mul_sub_right_distrib, one_mul, Nat.mul_add, mul_one, pow_two]
  omega

/-- Raising a unit to the power q-1 reaches the nonsplit relation and
preserves its cubic character when q is two modulo three. -/
theorem exists_nonsplit_cubic_character {q : ℕ} (hQ : Fintype.card E = q ^ 2) (hq : q % 3 = 2) :
    ∃ χ : Eˣ →* Multiplicative (ZMod 3),
      (∀ u : Eˣ, χ u = 1 ↔ ∃ v : Eˣ, u = v ^ 3) ∧
      ∀ j : ZMod 3, ∃ u : Eˣ, Multiplicative.toAdd (χ u) = j ∧ u ^ q = u⁻¹ := by
  classical
  have hdiv : 3 ∣ Fintype.card E - 1 := by
    rw [hQ, square_sub_one_factor]
    exact dvd_mul_of_dvd_right (by omega : 3 ∣ q + 1) (q - 1)
  obtain ⟨χ, hχ, hsurj⟩ := exists_cubic_character hdiv
  have hcast : ((q - 1 : ℕ) : ZMod 3) = 1 := by
    have h : q - 1 = 3 * (q / 3) + 1 := by omega
    rw [h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
  refine ⟨χ, hχ, fun j => ?_⟩
  obtain ⟨x, hx⟩ := hsurj j
  refine ⟨x ^ (q - 1), ?_, ?_⟩
  · rw [map_pow, toAdd_pow, nsmul_eq_mul, hcast, one_mul]
    exact hx
  · apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, ← pow_mul, ← square_sub_one_factor, ← hQ, ← Fintype.card_units]
    exact pow_card_eq_one

end Andreev.PowerTest

#print axioms Andreev.PowerTest.exists_cubic_character
#print axioms Andreev.PowerTest.exists_split_cubic_character
#print axioms Andreev.PowerTest.exists_nonsplit_cubic_character
