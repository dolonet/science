import Andreev.Projection

/-! # Capacity of prescribed evaluation lists -/

open scoped BigOperators
open Andreev.Projection (BoundedPolynomial boundedPolynomialEquiv boundedPolynomialFintype)

namespace DG285.Capacity

variable {K : Type*} [Field K] {k : ℕ}

/-- The difference of two bounded polynomials is zero if it vanishes at
`k + 1` distinct addresses. -/
theorem evaluation_injective (address : Fin (k + 1) ↪ K) :
    Function.Injective (fun p : BoundedPolynomial K k => fun i => p.val.eval (address i)) := by
  intro p q heval
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := address) address.injective
  · intro i
    rw [Polynomial.eval_sub, sub_eq_zero]
    exact congrFun heval i
  · have hdegree : (p.val - q.val).natDegree ≤ k := by
      simpa only [max_self] using Polynomial.natDegree_sub_le_of_le p.property q.property
    simpa only [Fintype.card_fin] using Nat.lt_succ_of_le hdegree

/-- Each selected address contributes the cardinality of its allowed set.
The source is indexed by any finite type with distinct polynomial representatives. -/
theorem card_le_list_product {Program : Type*} [Fintype Program]
    (polynomial : Program ↪ BoundedPolynomial K k)
    (address : Fin (k + 1) ↪ K) (allowed : Fin (k + 1) → Finset K)
    (hallowed : ∀ p i, (polynomial p).val.eval (address i) ∈ allowed i) :
    Fintype.card Program ≤ ∏ i, (allowed i).card := by
  classical
  let values (p : Program) (i : Fin (k + 1)) : allowed i :=
    ⟨(polynomial p).val.eval (address i), hallowed p i⟩
  have hinj : Function.Injective values := by
    intro p q heq
    apply polynomial.injective
    apply evaluation_injective address
    funext i
    exact congrArg Subtype.val (congrFun heq i)
  simpa only [Fintype.card_pi, Fintype.card_coe] using Fintype.card_le_of_injective values hinj

/-- The coefficient encoding gives the field-size bound even when fewer
than `k + 1` switch addresses are available. -/
theorem card_le_field_pow [Fintype K] {Program : Type*} [Fintype Program]
    (polynomial : Program ↪ BoundedPolynomial K k) :
    Fintype.card Program ≤ Fintype.card K ^ (k + 1) := by
  letI : Fintype (BoundedPolynomial K k) := boundedPolynomialFintype k
  calc
    Fintype.card Program ≤ Fintype.card (BoundedPolynomial K k) :=
      Fintype.card_le_of_injective polynomial polynomial.injective
    _ = Fintype.card (Fin (k + 1) → K) :=
      Fintype.card_congr (boundedPolynomialEquiv k)
    _ = Fintype.card K ^ (k + 1) := by simp

/-- Distinct bit patterns on switches with distinct singleton symbols
give distinct polynomial representatives regardless of the number of switches. -/
theorem singleton_polynomial_injective {Program Switch : Type*}
    (polynomial : Program → BoundedPolynomial K k)
    (address : Switch ↪ K) (symbol : Switch → Bool ↪ K) (bits : Program ↪ (Switch → Bool))
    (hvalues : ∀ p i, (polynomial p).val.eval (address i) = symbol i (bits p i)) :
    Function.Injective polynomial := by
  intro p q hpq
  apply bits.injective
  funext i
  apply (symbol i).injective
  rw [← hvalues p i, ← hvalues q i, hpq]

/-- At `k + 1` selected singleton switches the product bound is `2^(k + 1)`. -/
theorem card_le_singleton_switch_pow {Program Switch : Type*} [Fintype Program]
    (polynomial : Program → BoundedPolynomial K k)
    (address : Switch ↪ K) (symbol : Switch → Bool ↪ K) (bits : Program ↪ (Switch → Bool))
    (hvalues : ∀ p i, (polynomial p).val.eval (address i) = symbol i (bits p i))
    (selected : Fin (k + 1) ↪ Switch) :
    Fintype.card Program ≤ 2 ^ (k + 1) := by
  classical
  let representatives : Program ↪ BoundedPolynomial K k :=
    ⟨polynomial, singleton_polynomial_injective polynomial address symbol bits hvalues⟩
  let allowed (i : Fin (k + 1)) := Finset.univ.map (symbol (selected i))
  have hallowed (p : Program) (i : Fin (k + 1)) :
      (representatives p).val.eval ((selected.trans address) i) ∈ allowed i := by
    change (polynomial p).val.eval (address (selected i)) ∈ allowed i
    rw [hvalues]
    exact Finset.mem_map.mpr ⟨bits p (selected i), Finset.mem_univ _, rfl⟩
  simpa [allowed] using
    card_le_list_product representatives (selected.trans address) allowed hallowed

/-- Singleton programs also obey the unrestricted coefficient bound. -/
theorem card_le_singleton_field_pow [Fintype K] {Program Switch : Type*} [Fintype Program]
    (polynomial : Program → BoundedPolynomial K k)
    (address : Switch ↪ K) (symbol : Switch → Bool ↪ K) (bits : Program ↪ (Switch → Bool))
    (hvalues : ∀ p i, (polynomial p).val.eval (address i) = symbol i (bits p i)) :
    Fintype.card Program ≤ Fintype.card K ^ (k + 1) :=
  card_le_field_pow ⟨polynomial, singleton_polynomial_injective polynomial address symbol bits hvalues⟩

#print axioms evaluation_injective
#print axioms card_le_list_product
#print axioms card_le_field_pow
#print axioms singleton_polynomial_injective
#print axioms card_le_singleton_switch_pow
#print axioms card_le_singleton_field_pow

end DG285.Capacity
