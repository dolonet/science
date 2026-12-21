import ReadableTable
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Free

namespace Andreev.NearTable

open scoped BigOperators

/-- Distinct bit words have distinct sums in a basis over the prime field. -/
theorem binary_basis (K : Type) [Field K] [Fintype K] [CharP K 2]
    {n : ℕ} (card : Fintype.card K = 2 ^ n) :
    ∃ v : Fin n → K, (∀ i, v i ≠ 0) ∧
      Function.Injective (fun x : Fin n → Bool => ∑ i, if x i then v i else 0) := by
  classical
  letI : Algebra (ZMod 2) K := ZMod.algebra K 2
  letI : Module.Finite (ZMod 2) K :=
    ⟨⟨Finset.univ, by rw [Finset.coe_univ, Submodule.span_univ]⟩⟩
  have rank : FiniteDimensional.finrank (ZMod 2) K = n := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    simpa only [ZMod.card, card] using
      (card_eq_pow_finrank (K := ZMod 2) (V := K)).symm
  let b := FiniteDimensional.finBasisOfFinrankEq (ZMod 2) K rank
  refine ⟨b, b.ne_zero, ?_⟩
  let coeff (x : Fin n → Bool) (i : Fin n) : ZMod 2 := if x i then 1 else 0
  have synthesis (x : Fin n → Bool) :
      b.equivFun.symm (coeff x) = ∑ i, if x i then b i else 0 := by
    rw [b.equivFun_symm_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : x i = true <;> simp [coeff, h]
  intro x y h
  have hsum : b.equivFun.symm (coeff x) = b.equivFun.symm (coeff y) := by
    simpa only [synthesis] using h
  have hcoeff := b.equivFun.symm.injective hsum
  funext i
  have hi := congrFun hcoeff i
  cases hx : x i <;> cases hy : y i <;> simp_all [coeff]

/-- A field of order `2^n` exists for each positive `n`. -/
theorem binary_field_exists {n : ℕ} (hn : 0 < n) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2),
      Fintype.card K = 2 ^ n := by
  exact ⟨GaloisField 2 n, inferInstance, inferInstance, inferInstance,
    GaloisField.card 2 n hn.ne'⟩

end Andreev.NearTable

#print axioms Andreev.NearTable.binary_basis
#print axioms Andreev.NearTable.binary_field_exists
