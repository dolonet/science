import RootDigits

/-! Distribute exactly two copies of each factor between the ordered roots. -/

open Polynomial DG285.Sign DG285.SignedRecovery
open scoped BigOperators

namespace Andreev.Digits

variable {E J : Type*} [Field E] [Fintype J]

noncomputable def plus (H : J → E[X]) (g : Eˣ) (c : J → Fin 3) : E[X] :=
  C (g : E) * ∏ j, H j ^ (c j).val

noncomputable def minus (H : J → E[X]) (g : Eˣ) (c : J → Fin 3) : E[X] :=
  C (↑(g⁻¹) : E) * ∏ j, H j ^ (2 - (c j).val)

noncomputable def pair (H : J → E[X]) (g : Eˣ) (c : J → Fin 3) :
    Roots (∏ j, H j) (plus H g c + minus H g c) where
  first := plus H g c
  second := minus H g c
  sum_eq := rfl
  prod_eq := by
    rw [plus, minus, mul_mul_mul_comm, ← C_mul, Units.mul_inv, C_1, one_mul,
        ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (c j).isLt)]

theorem anchors (H : J → E[X]) (g : Eˣ) (c : J → Fin 3)
    {e : E} (he : ∀ j, (H j).eval e = 1) :
    (plus H g c).eval e = (g : E) ∧ (minus H g c).eval e = ↑(g⁻¹ : Eˣ) := by
  simp [plus, minus, eval_prod, he]

theorem degree_bound (H : J → E[X]) (g : Eˣ) (c : J → Fin 3)
    (hd : ∀ j, (H j).degree = 3) :
    (plus H g c + minus H g c).natDegree ≤ 6 * Fintype.card J := by
  have aux (a : E) (b : J → ℕ) (hb : ∀ i, b i ≤ 2) :
      (C a * ∏ j, H j ^ b j).natDegree ≤ 6 * Fintype.card J := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : J, 6 := by
        apply Finset.sum_le_sum
        intro j _
        have hh : (H j).natDegree = 3 := natDegree_eq_of_degree_eq_some (hd j)
        rw [natDegree_pow, hh]
        have := hb j
        omega
      _ = _ := by simp [Nat.mul_comm]
  exact (natDegree_add_le _ _).trans (max_le
    (aux _ (fun j => (c j).val) fun j => Nat.le_of_lt_succ (c j).isLt)
    (aux _ (fun j => 2 - (c j).val) fun _ => Nat.sub_le _ _))

theorem conjugate (H : J → E[X]) (g : Eˣ) (c : J → Fin 3)
    (σ : E →+* E) (τ : J ≃ J) (hconj : ∀ j, (H j).map σ = H (τ j))
    (hg : σ (g : E) = (↑(g⁻¹) : E))
    (hc : ∀ j, (c j).val + (c (τ j)).val = 2) :
    (plus H g c).map σ = minus H g c := by
  rw [plus, minus, Polynomial.map_mul, map_C, hg, Polynomial.map_prod]
  congr 1
  refine Fintype.prod_equiv τ _ _ fun j => ?_
  rw [Polynomial.map_pow, hconj]
  have hw : (c j).val = 2 - (c (τ j)).val := by have := hc j; omega
  rw [hw]

#print axioms pair
#print axioms anchors
#print axioms degree_bound
#print axioms conjugate

end Andreev.Digits
