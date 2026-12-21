import PowerJetBounds
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators
open Polynomial

namespace Andreev.PowerJets

section Coefficients

variable {R : Type*} [Semiring R] {k : ℕ}

private noncomputable def polyOfCoeffs (u : Fin k → R) : Polynomial R :=
  ∑ j : Fin k, monomial (j : ℕ) (u j)

private theorem polyOfCoeffs_coeff (u : Fin k → R) (j : Fin k) :
    (polyOfCoeffs u).coeff j = u j := by
  rw [polyOfCoeffs, finset_sum_coeff, Finset.sum_eq_single j]
  · rw [coeff_monomial, if_pos rfl]
  · intro l _ hlj
    rw [coeff_monomial, if_neg (fun h => hlj (Fin.val_injective h))]
  · simp

private theorem polyOfCoeffs_injective :
    Function.Injective (polyOfCoeffs (R := R) (k := k)) := by
  intro u v huv
  funext j
  simpa only [polyOfCoeffs_coeff] using congrArg (fun p : Polynomial R => p.coeff j) huv

private theorem polyOfCoeffs_natDegree (u : Fin k → R) (hk : 0 < k) :
    (polyOfCoeffs u).natDegree < k := by
  rw [← Nat.le_pred_iff_lt hk]
  exact natDegree_sum_le_of_forall_le _ _
    (fun j _ => (natDegree_monomial_le (u j)).trans ((Nat.le_pred_iff_lt hk).mpr j.isLt))

private theorem rectangle_inner_bound {b t : ℕ} (u : Fin b → Fin t → R)
    (hb : 0 < b) (ht : 0 < t) (j : ℕ) :
    ((polyOfCoeffs (fun i => polyOfCoeffs (u i))).coeff j).natDegree < t := by
  by_cases hj : j < b
  · rw [show j = (⟨j, hj⟩ : Fin b).val from rfl, polyOfCoeffs_coeff]
    exact polyOfCoeffs_natDegree _ ht
  · rw [coeff_eq_zero_of_natDegree_lt
      ((polyOfCoeffs_natDegree _ hb).trans_le (Nat.le_of_not_gt hj))]
    simpa using ht

end Coefficients

section Kernel

variable {F : Type*} [Field F]

local notation "R" => Polynomial F
local notation "L" => FractionRing (Polynomial F)

private theorem powerJet_sub (A B A' B' : Polynomial R) (H : R) (n : ℕ) :
    powerJet (A - A') (B - B') H n = powerJet A B H n - powerJet A' B' H n := by
  apply eq_sub_iff_add_eq.mpr
  rw [← powerJet_add, sub_add_cancel, sub_add_cancel]

/-- The strict inequality between the numbers of coefficients and equations
leaves a nonzero pair satisfying the first m power-jet equations. -/
theorem exists_nonzero_powerJet_kernel [Fintype F] (H : R) (n : ℕ)
    {b m c d : ℕ} (hH : H ≠ 0) (hd : H.natDegree ≤ d) (hb : 0 < b)
    (hm : 2 ≤ m) (heven : m % 2 = 0)
    (hcount : m * (b + m / 2 + c) + d * m.choose 2 < (m + c) * b) :
    ∃ A B : Polynomial R,
      (A ≠ 0 ∨ B ≠ 0) ∧ A.natDegree < b ∧ B.natDegree < b ∧
        (∀ j, (A.coeff j).natDegree < m / 2 + c) ∧
        (∀ j, (B.coeff j).natDegree < m / 2) ∧
        (∀ i < m, (powerJet A B H n).coeff i = 0) := by
  classical
  let Input := (Fin b → Fin (m / 2 + c) → F) × (Fin b → Fin (m / 2) → F)
  let A (x : Input) := polyOfCoeffs (fun i => polyOfCoeffs (x.1 i))
  let B (x : Input) := polyOfCoeffs (fun i => polyOfCoeffs (x.2 i))
  have ht : 0 < m / 2 := by omega
  have hAx (x : Input) := polyOfCoeffs_natDegree (fun i => polyOfCoeffs (x.1 i)) hb
  have hBx (x : Input) := polyOfCoeffs_natDegree (fun i => polyOfCoeffs (x.2 i)) hb
  have hAt (x : Input) := rectangle_inner_bound x.1 hb (by omega : 0 < m / 2 + c)
  have hBt (x : Input) := rectangle_inner_bound x.2 hb ht
  let width (i : ℕ) := b + m / 2 + c + i * d
  have hclears (x : Input) (i : ℕ) :
      ∃ U : R, algebraMap R L H ^ i * (powerJet (A x) (B x) H n).coeff i =
        algebraMap R L U ∧ U.natDegree < width i :=
    powerJet_manuscript_degree (A x) (B x) H hH hd (hAx x) (hBx x) (hAt x) (hBt x)
  let cleared (x : Input) (i : ℕ) : R := Classical.choose (hclears x i)
  have hcleared (x : Input) (i : ℕ) :
      algebraMap R L H ^ i * (powerJet (A x) (B x) H n).coeff i =
          algebraMap R L (cleared x i) ∧ (cleared x i).natDegree < width i :=
    Classical.choose_spec (hclears x i)
  let Output := (i : Fin m) → Fin (width i) → F
  let encode (x : Input) : Output := fun i j => (cleared x i).coeff j

  have hhalf : m / 2 + c + m / 2 = m + c := by omega
  have hin : Fintype.card Input = Fintype.card F ^ ((m + c) * b) := by
    simp only [Input, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      ← pow_mul, ← pow_add, ← Nat.add_mul, hhalf]
  have hout : Fintype.card Output = Fintype.card F ^ (∑ i : Fin m, width i) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  have hwidth : (∑ i : Fin m, width i) < (m + c) * b := by
    rw [Fin.sum_univ_eq_sum_range width m]
    exact (powerJet_equation_count width m b c d (fun _ _ => le_rfl)).trans_lt hcount
  have hcollision : ¬ Function.Injective encode := by
    intro hinj
    have hcard := Fintype.card_le_of_injective encode hinj
    rw [hin, hout] at hcard
    exact (not_le_of_gt (Nat.pow_lt_pow_right Fintype.one_lt_card hwidth)) hcard

  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hcollision
  have hpair : A x - A y ≠ 0 ∨ B x - B y ≠ 0 := by
    by_contra! h
    obtain ⟨ha, hb'⟩ := h
    have h1 : x.1 = y.1 := by
      funext i
      exact polyOfCoeffs_injective (congrFun (polyOfCoeffs_injective (sub_eq_zero.mp ha)) i)
    have h2 : x.2 = y.2 := by
      funext i
      exact polyOfCoeffs_injective (congrFun (polyOfCoeffs_injective (sub_eq_zero.mp hb')) i)
    exact hne (Prod.ext h1 h2)

  refine ⟨A x - A y, B x - B y, hpair, ?_, ?_, ?_, ?_, ?_⟩
  · exact (natDegree_sub_le _ _).trans_lt (max_lt (hAx x) (hAx y))
  · exact (natDegree_sub_le _ _).trans_lt (max_lt (hBx x) (hBx y))
  · intro j
    rw [coeff_sub]
    exact (natDegree_sub_le _ _).trans_lt (max_lt (hAt x j) (hAt y j))
  · intro j
    rw [coeff_sub]
    exact (natDegree_sub_le _ _).trans_lt (max_lt (hBt x j) (hBt y j))
  · intro i hi
    have hrep : cleared x i = cleared y i := by
      ext j
      by_cases hj : j < width i
      · exact congrFun (congrFun hxy ⟨i, hi⟩) ⟨j, hj⟩
      · rw [coeff_eq_zero_of_natDegree_lt
            ((hcleared x i).2.trans_le (Nat.le_of_not_gt hj)),
          coeff_eq_zero_of_natDegree_lt
            ((hcleared y i).2.trans_le (Nat.le_of_not_gt hj))]
    rw [powerJet_sub, coeff_sub, sub_eq_zero]
    have hmul :
        algebraMap R L H ^ i * (powerJet (A x) (B x) H n).coeff i =
          algebraMap R L H ^ i * (powerJet (A y) (B y) H n).coeff i := by
      rw [(hcleared x i).1, (hcleared y i).1, hrep]
    have hmap : algebraMap R L H ≠ 0 :=
      fun h => hH (IsFractionRing.injective R L (by simpa using h))
    exact mul_left_cancel₀ (pow_ne_zero i hmap) hmul

end Kernel

#print axioms exists_nonzero_powerJet_kernel

end Andreev.PowerJets
