import PowerJetBounds
import PowerSubstitution
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient

open Polynomial Andreev.PowerJets

namespace Andreev.PowerTest

variable {K : Type*} [Field K]

local notation "R" => Polynomial K
local notation "L" => FractionRing (Polynomial K)

private noncomputable def translate (x : K) : R →+* R :=
  eval₂RingHom C (X + C x)

@[simp] private theorem translate_C (x a : K) : translate x (C a) = C a := by
  simp [translate]

@[simp] private theorem translate_X (x : K) : translate x X = X + C x := by
  simp [translate]

private theorem translate_neg_translate (x : K) (P : R) :
    translate (-x) (translate x P) = P := by
  have he : (translate (-x)).comp (translate x) = RingHom.id R := by
    apply Polynomial.ringHom_ext
    · simp
    · simp [C_neg, add_assoc]
  exact DFunLike.congr_fun he P

/-- Clear the normalization in the rational jet before evaluating its
coefficients. The constant factor on the first summand is (H^n). -/
private theorem map_clearedJet (A B : Polynomial R) (H : R) (n : ℕ) (hH : H ≠ 0) :
    (C (H ^ n) * diagonalShift A + diagonalShift B * shiftPolynomial H ^ n).map
      (algebraMap R L) = C (algebraMap R L H ^ n) * powerJet A B H n := by
  let e := algebraMap R L
  have he : e H ≠ 0 := fun h => hH (IsFractionRing.injective R L (by simpa [e] using h))
  change (_ : Polynomial R).map e = C (e H ^ n) * _
  have hnorm : C (e H) * ((shiftPolynomial H).map e * C ((e H)⁻¹)) =
      (shiftPolynomial H).map e := by
    rw [mul_left_comm, ← map_mul, mul_inv_cancel he, map_one, mul_one]
  simp only [powerJet, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C,
    map_pow, mul_add]
  congr 1
  calc
    (diagonalShift B).map e * (shiftPolynomial H).map e ^ n =
        (diagonalShift B).map e * (C (e H) * ((shiftPolynomial H).map e * C ((e H)⁻¹))) ^ n := by
      rw [hnorm]
    _ = _ := by
      rw [mul_pow, ← map_pow C (e H) n]
      ac_rfl

private theorem specialize_diagonalShift (x : K) (P : Polynomial R) :
    (diagonalShift P).map (evalRingHom x) =
      P.eval₂ (C.comp (evalRingHom x)) (X + C x) := by
  let f := mapRingHom (evalRingHom x)
  change f (P.eval₂ C (X + C X)) = _
  rw [hom_eval₂]
  have hC : f.comp C = C.comp (evalRingHom x) := by
    exact RingHom.ext fun U => by simp [f]
  rw [hC]
  simp [f]

private theorem specialize_shiftPolynomial (x : K) (H : R) :
    (shiftPolynomial H).map (evalRingHom x) = translate x H := by
  rw [shiftPolynomial, specialize_diagonalShift, eval₂_map]
  have hC : ((C : K →+* R).comp (evalRingHom x)).comp C = C := by
    ext a : 1
    simp
  rw [hC]
  rfl

/-- After translating by x, the two substitutions agree in any quotient
that kills (X^Q), where (Q) is the field cardinality. -/
private theorem substPower_taylor_mod [Fintype K] {S : Type*} [CommRing S]
    (x : K) (q : R →+* S) (hq : q (X ^ Fintype.card K) = 0) (P : Polynomial R) :
    q (translate x (substPower (Fintype.card K) P)) =
      q ((diagonalShift P).map (evalRingHom x)) := by
  let τ := translate x
  let e := (expand K (Fintype.card K)).toRingHom
  have hpow : (X + C x) ^ Fintype.card K = X ^ Fintype.card K + C x := by
    rw [← FiniteField.expand_card, map_add, expand_X, expand_C]
  have hc : q.comp (τ.comp e) = q.comp (C.comp (evalRingHom x)) := by
    apply Polynomial.ringHom_ext
    · intro a
      change q (translate x (expand K (Fintype.card K) (C a))) = q (C ((C a).eval x))
      rw [expand_C, translate_C, eval_C]
    · simp only [RingHom.comp_apply]
      rw [show e X = X ^ Fintype.card K from expand_X _, map_pow]
      change q ((translate x X) ^ Fintype.card K) = q (C (X.eval x))
      rw [translate_X, hpow, map_add, hq, zero_add, eval_X]
  rw [specialize_diagonalShift]
  change (q.comp τ) (P.eval₂ e X) = q (P.eval₂ (C.comp (evalRingHom x)) (X + C x))
  rw [hom_eval₂, hom_eval₂]
  simp only [RingHom.comp_assoc, RingHom.comp_apply, hc, show τ X = X + C x from translate_X x]

/-- The first m rational jet coefficients certify multiplicity at a
successful point, including the endpoint (m=Q). -/
theorem powerJet_root_multiplicity [Fintype K] (A B : Polynomial R) (H : R)
    (x : K) (n m : ℕ) (hm : m ≤ Fintype.card K) (hx : H.eval x ^ n = 1)
    (hne : H.eval x ≠ 0) (hjet : ∀ i < m, (powerJet A B H n).coeff i = 0) :
    (X - C x) ^ m ∣
      substPower (Fintype.card K) A + substPower (Fintype.card K) B * H ^ n := by
  have hH : H ≠ 0 := fun e => hne (by simp [e])
  let J := C (H ^ n) * diagonalShift A + diagonalShift B * shiftPolynomial H ^ n
  let Ψ := substPower (Fintype.card K) A + substPower (Fintype.card K) B * H ^ n
  have hJ : (X : Polynomial R) ^ m ∣ J := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    apply IsFractionRing.injective R L
    rw [← coeff_map, show J.map (algebraMap R L) = _ from map_clearedJet A B H n hH]
    rw [coeff_C_mul, hjet i hi, mul_zero, map_zero]
  let I := Ideal.span ({(X : R) ^ m} : Set R)
  let q := Ideal.Quotient.mk I
  have hq : q (X ^ Fintype.card K) = 0 :=
    (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr (pow_dvd_pow _ hm)
  have hspecialized : q (J.map (evalRingHom x)) = 0 := by
    apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
    simpa only [Polynomial.map_pow, map_X] using Polynomial.map_dvd (evalRingHom x) hJ
  have hshift : q (translate x Ψ) = 0 := by
    simp only [Ψ, map_add, map_mul, map_pow]
    rw [substPower_taylor_mod x q hq A, substPower_taylor_mod x q hq B]
    have hfac : q (C (H.eval x)) ^ n = 1 := by rw [← map_pow, ← map_pow, hx, map_one, map_one]
    simpa only [J, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C,
      map_pow, coe_evalRingHom, hfac, one_mul, specialize_shiftPolynomial,
      map_add, map_mul] using hspecialized
  obtain ⟨W, hW⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).mp hshift
  refine ⟨translate (-x) W, ?_⟩
  have hW' := congrArg (translate (-x)) hW
  simpa only [translate_neg_translate, map_mul, map_pow, translate_X,
    C_neg, sub_eq_add_neg] using hW'

#print axioms powerJet_root_multiplicity

end Andreev.PowerTest
