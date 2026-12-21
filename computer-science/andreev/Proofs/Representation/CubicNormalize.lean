import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent

open Polynomial

namespace Andreev.PowerTest

variable {E J T : Type*} [Field E]

/-- Divide a polynomial by its value at the anchor. -/
noncomputable def cubic_anchor_normalize (P : E[X]) (x : E) : E[X] :=
  C (P.eval x)⁻¹ * P

/-- The unit representing the value after normalization. -/
def cubic_anchor_unit (u : J → T → Eˣ) (e : T) (j : J) (t : T) : Eˣ :=
  u j t / u j e

/-- Subtract the anchor label from every label in the column. -/
def cubic_anchor_column (χ : Eˣ →* Multiplicative (ZMod 3))
    (u : J → T → Eˣ) (e : T) (j : J) (t : T) : ZMod 3 :=
  Multiplicative.toAdd (χ (u j t)) - Multiplicative.toAdd (χ (u j e))

theorem eval_cubic_anchor_normalize_anchor {P : E[X]} {x : E} (hx : P.eval x ≠ 0) :
    (cubic_anchor_normalize P x).eval x = 1 := by
  rw [cubic_anchor_normalize, eval_mul, eval_C, inv_mul_cancel hx]

/-- Anchor normalization preserves irreducibility and degree and fixes the
value at the anchor to one. -/
theorem cubic_anchor_normalize_spec {P : E[X]} (hP : Irreducible P)
    (hdegree : P.degree = 3) (x : E) :
    Irreducible (cubic_anchor_normalize P x) ∧
      (cubic_anchor_normalize P x).degree = 3 ∧
      (cubic_anchor_normalize P x).eval x = 1 := by
  have hx : P.eval x ≠ 0 := by
    intro hroot
    have h := degree_eq_one_of_irreducible_of_root hP hroot
    rw [hdegree] at h
    exact (by decide : (3 : WithBot ℕ) ≠ 1) h
  have hinv := inv_ne_zero hx
  refine ⟨?_, ?_, eval_cubic_anchor_normalize_anchor hx⟩
  · exact (irreducible_isUnit_mul (isUnit_C.mpr (IsUnit.mk0 _ hinv))).mpr hP
  · rw [cubic_anchor_normalize, degree_C_mul hinv, hdegree]

theorem coe_cubic_anchor_unit {P : J → E[X]} {y : T → E} {u : J → T → Eˣ}
    (hu : ∀ j t, (u j t : E) = (P j).eval (y t)) (e : T) (j : J) (t : T) :
    (cubic_anchor_unit u e j t : E) = (cubic_anchor_normalize (P j) (y e)).eval (y t) := by
  rw [cubic_anchor_unit, cubic_anchor_normalize, eval_mul, eval_C, Units.val_div_eq_div_val,
    hu, hu, div_eq_mul_inv, mul_comm]

theorem toAdd_cubic_anchor_unit (χ : Eˣ →* Multiplicative (ZMod 3))
    (u : J → T → Eˣ) (e : T) (j : J) (t : T) :
    Multiplicative.toAdd (χ (cubic_anchor_unit u e j t)) = cubic_anchor_column χ u e j t := by
  rw [cubic_anchor_unit, _root_.map_div, toAdd_div, cubic_anchor_column]

private theorem eq_of_associated_of_eval_one {P Q : E[X]} {x : E}
    (hP : P.eval x = 1) (hQ : Q.eval x = 1) (hPQ : Associated P Q) : P = Q := by
  obtain ⟨w, hw⟩ := hPQ
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp w.isUnit
  rw [← hc] at hw
  have ha := congrArg (Polynomial.eval x) hw
  rw [eval_mul, eval_C, hP, hQ, one_mul] at ha
  simpa only [ha, map_one, mul_one] using hw

variable {P : J → E[X]} {y : T → E} {u : J → T → Eˣ}
variable (hu : ∀ j t, (u j t : E) = (P j).eval (y t))
variable {χ : Eˣ →* Multiplicative (ZMod 3)} {e : T}
variable (hli : LinearIndependent (ZMod 3) (cubic_anchor_column χ u e))

/-- Associated factors must have the same index when the anchor-subtracted
columns are linearly independent. -/
theorem cubic_anchor_eq_index_of_associated {j k : J}
    (hassoc : Associated (cubic_anchor_normalize (P j) (y e))
      (cubic_anchor_normalize (P k) (y e))) : j = k := by
  let H := fun i => cubic_anchor_normalize (P i) (y e)
  have hEval (i : J) : (H i).eval (y e) = 1 :=
    eval_cubic_anchor_normalize_anchor (hu i e ▸ (u i e).ne_zero)
  have heq := eq_of_associated_of_eval_one (hEval j) (hEval k) hassoc
  apply hli.injective
  funext t
  have hv : cubic_anchor_unit u e j t = cubic_anchor_unit u e k t := by
    apply Units.ext
    rw [coe_cubic_anchor_unit hu, coe_cubic_anchor_unit hu]
    exact congrArg (Polynomial.eval (y t)) heq
  rw [← toAdd_cubic_anchor_unit, ← toAdd_cubic_anchor_unit, hv]

/-- The monic representatives of the normalized factors are injectively
indexed. -/
theorem cubic_anchor_normalize_injective [DecidableEq E] :
    Function.Injective (fun j => normalize (cubic_anchor_normalize (P j) (y e))) := by
  intro j k h
  apply cubic_anchor_eq_index_of_associated hu hli
  exact dvd_dvd_iff_associated.mp (normalize_eq_normalize_iff.mp h)

private theorem eval_map_at_fixed {p : E[X]} {σ : E →+* E} {x : E} (hx : σ x = x) :
    (p.map σ).eval x = σ (p.eval x) := by
  conv_lhs => rw [← hx, eval_map, eval₂_at_apply]

/-- On a fixed row, raising the normalized value to the power q represents
evaluation of the conjugate polynomial. -/
theorem coe_cubic_anchor_unit_pow {q : ℕ} (σ : E →+* E) (hσ : ∀ x : E, σ x = x ^ q)
    {t : T} (ht : σ (y t) = y t) (e : T) (j : J) :
    ((cubic_anchor_unit u e j t) ^ q : Eˣ).val =
      ((cubic_anchor_normalize (P j) (y e)).map σ).eval (y t) := by
  rw [Units.val_pow_eq_pow_val, coe_cubic_anchor_unit hu, eval_map_at_fixed ht, hσ]

private theorem toAdd_cubic_character_pow (χ : Eˣ →* Multiplicative (ZMod 3))
    (v : Eˣ) (q : ℕ) :
    Multiplicative.toAdd (χ (v ^ q)) = (q : ZMod 3) * Multiplicative.toAdd (χ v) := by
  rw [map_pow, toAdd_pow, nsmul_eq_mul]

/-- The quotient of the normalized value by its conjugate has the
anchor-subtracted character multiplied by 1 - q. -/
theorem toAdd_cubic_anchor_unit_div_pow (χ : Eˣ →* Multiplicative (ZMod 3))
    (u : J → T → Eˣ) (e : T) (j : J) (t : T) (q : ℕ) :
    Multiplicative.toAdd (χ (cubic_anchor_unit u e j t / (cubic_anchor_unit u e j t) ^ q)) =
      (1 - (q : ZMod 3)) * cubic_anchor_column χ u e j t := by
  rw [_root_.map_div, toAdd_div, toAdd_cubic_character_pow, toAdd_cubic_anchor_unit,
    sub_mul, one_mul]

/-- In the nonsplit case the Frobenius conjugate of every factor is
nonassociated to every original factor, including that factor itself. -/
theorem cubic_anchor_normalize_not_associated_map {q : ℕ} (hq : q % 3 = 2)
    (σ : E →+* E) (hσ : ∀ x : E, σ x = x ^ q) (hy : ∀ t, σ (y t) = y t)
    (j k : J) :
    ¬ Associated (cubic_anchor_normalize (P j) (y e))
      ((cubic_anchor_normalize (P k) (y e)).map σ) := by
  intro hassoc
  let H := fun i => cubic_anchor_normalize (P i) (y e)
  have hEval (i : J) : (H i).eval (y e) = 1 :=
    eval_cubic_anchor_normalize_anchor (hu i e ▸ (u i e).ne_zero)
  have hMapAnchor : ((H k).map σ).eval (y e) = 1 := by
    rw [eval_map_at_fixed (hy e), hEval, map_one]
  have heq := eq_of_associated_of_eval_one (hEval j) hMapAnchor hassoc
  have hcast : (q : ZMod 3) = 2 := by rw [← ZMod.natCast_mod q 3, hq]; rfl
  have hcols : (1 : ZMod 3) • cubic_anchor_column χ u e j = (2 : ZMod 3) • cubic_anchor_column χ u e k := by
    funext t
    have hv : cubic_anchor_unit u e j t = (cubic_anchor_unit u e k t) ^ q := by
      apply Units.ext
      rw [coe_cubic_anchor_unit hu, coe_cubic_anchor_unit_pow hu σ hσ (hy t)]
      exact congrArg (Polynomial.eval (y t)) heq
    simpa only [Pi.smul_apply, smul_eq_mul, one_mul, toAdd_cubic_anchor_unit, hcast] using
      (congrArg (fun v => Multiplicative.toAdd (χ v)) hv).trans
        (toAdd_cubic_character_pow χ (cubic_anchor_unit u e k t) q)
  have hjk := hli.eq_of_smul_apply_eq_smul_apply 1 2 j k one_ne_zero hcols
  subst k
  exact (by decide : (1 : ZMod 3) ≠ 2) (smul_left_injective (ZMod 3) (hli.ne_zero j) hcols)

#print axioms cubic_anchor_normalize_spec
#print axioms coe_cubic_anchor_unit
#print axioms toAdd_cubic_anchor_unit
#print axioms cubic_anchor_eq_index_of_associated
#print axioms cubic_anchor_normalize_injective
#print axioms coe_cubic_anchor_unit_pow
#print axioms toAdd_cubic_anchor_unit_div_pow
#print axioms cubic_anchor_normalize_not_associated_map

end Andreev.PowerTest
