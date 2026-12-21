import WordArrayBuild
import MembershipField

open Polynomial
open DG285.Membership
open scoped BigOperators

namespace Andreev.Bit

/-- The published digit equivalence places the least significant digit at index zero. -/
theorem digit_value (p d : ℕ) [Fact p.Prime] (a : Fin (p ^ d)) (i : Fin d) :
    (FieldInput.digits p d a i).val = (a.val / p ^ i.val) % p := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  change (((a.val / ∏ _ : Fin i.val, p) % p : ℕ) : ZMod p).val = _
  rw [ZMod.val_natCast, Nat.mod_mod]
  simp

/-- The representative has the given digit as each lower coefficient, and zero above them. -/
theorem coefficient_value (p d : ℕ) [Fact p.Prime] (a : Fin (p ^ d)) (j : ℕ) :
    ((FieldInput.representative (FieldInput.digits p d a)).coeff j).val =
      if j < d then (a.val / p ^ j) % p else 0 := by
  by_cases hj : j < d
  · let i : Fin d := ⟨j, hj⟩
    have hcoeff (k : Fin d) :
        (FieldInput.representative (FieldInput.digits p d a)).coeff k.val =
          FieldInput.digits p d a k := by
      simp only [FieldInput.representative, finset_sum_coeff, coeff_monomial, Fin.val_eq_val]
      simpa only [Finset.mem_univ, if_true] using
        Finset.sum_ite_eq' Finset.univ k (FieldInput.digits p d a)
    rw [if_pos hj]
    change ((FieldInput.representative (FieldInput.digits p d a)).coeff i.val).val = _
    rw [hcoeff i, digit_value]
  · have hcoeff : (FieldInput.representative (FieldInput.digits p d a)).coeff j = 0 := by
      simp only [FieldInput.representative, finset_sum_coeff, coeff_monomial]
      apply Finset.sum_eq_zero
      intro i _
      have hne : (i : ℕ) ≠ j := fun h => hj (h ▸ i.isLt)
      simp [hne]
    rw [if_neg hj, hcoeff, ZMod.val_zero]

#print axioms digit_value
#print axioms coefficient_value

end Andreev.Bit
