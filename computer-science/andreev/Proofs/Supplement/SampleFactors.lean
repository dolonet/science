import SampleImages
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.IntervalCases

namespace Andreev.SampleField

open Polynomial

private theorem H_natDegree : H.natDegree = 3 := by
  have inv_ne : (19 : F)⁻¹ ≠ 0 := by decide
  unfold H
  rw [natDegree_C_mul inv_ne]
  change ((X : Polynomial F)^3 - C (3 : F) * X + C (1 : F)).natDegree = 3
  rw [natDegree_add_C, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_C_mul_X _ (show (3 : F) ≠ 0 by decide), natDegree_X_pow]
  decide

theorem H_irreducible : Irreducible H := by
  have hH : H ≠ 0 := by
    intro hz
    exact H_ne_zero 0 (by rw [hz, eval_zero])
  refine irreducible_iff.mpr ⟨?_, ?_⟩
  · intro hu
    have hd := natDegree_eq_zero_of_isUnit hu
    rw [H_natDegree] at hd
    exact (by decide : (3 : ℕ) ≠ 0) hd
  · intro A B hp
    by_contra h
    have ha : A ≠ 0 := by
      intro hz
      exact hH (by rw [hp, hz, zero_mul])
    have hb : B ≠ 0 := by
      intro hz
      exact hH (by rw [hp, hz, mul_zero])
    have degree_pos (P : Polynomial F) (hp0 : P ≠ 0) (hpu : ¬ IsUnit P) :
        0 < P.natDegree := by
      refine Nat.pos_of_ne_zero (fun hz => hpu (isUnit_iff_degree_eq_zero.mpr ?_))
      rw [degree_eq_natDegree hp0, hz]
      rfl
    have posa := degree_pos A ha (fun hu => h (Or.inl hu))
    have posb := degree_pos B hb (fun hu => h (Or.inr hu))
    have hsum : A.natDegree + B.natDegree = 3 := by
      rw [← natDegree_mul ha hb, ← hp, H_natDegree]
    have root_of_one (P : Polynomial F) (hp0 : P ≠ 0) (hd : P.natDegree = 1) :
        ∃ x, P.eval x = 0 :=
      exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hp0, hd]; rfl)
    have cases : A.natDegree = 1 ∨ B.natDegree = 1 := by omega
    rcases cases with hd | hd
    · obtain ⟨x, hx⟩ := root_of_one A ha hd
      exact H_ne_zero x (by rw [hp, eval_mul, hx, zero_mul])
    · obtain ⟨x, hx⟩ := root_of_one B hb hd
      exact H_ne_zero x (by rw [hp, eval_mul, hx, mul_zero])

private theorem H_eval_three : H.eval 3 = 1 := by
  rw [eval_H]
  decide

theorem factor_options {A B : Polynomial F} (prod : A * B = H^2) (ha : A.eval 3 = 3) :
    (A = 3 * H ∧ B = C (3 : F)⁻¹ * H) ∨ (A = 3 * H^2 ∧ B = C (3 : F)⁻¹) ∨
      (A = 3 ∧ B = C (3 : F)⁻¹ * H^2) := by
  obtain ⟨i, hi, hAssoc⟩ := (dvd_prime_pow H_irreducible.prime 2).mp ⟨B, prod.symm⟩
  obtain ⟨u, hu⟩ := hAssoc.symm
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hc] at hu
  have hc3 : c = 3 := by
    have he := congrArg (eval (3 : F)) hu
    simpa [H_eval_three, ha] using he
  have hA : A = 3 * H^i := by
    rw [← hu, hc3, mul_comm]
    rfl
  have hn : A ≠ 0 := by
    intro hz
    rw [hz, eval_zero] at ha
    exact (show (0 : F) ≠ 3 by decide) ha
  have scale : (3 : Polynomial F) * C (3 : F)⁻¹ = 1 := by
    change C (3 : F) * C (3 : F)⁻¹ = C 1
    rw [← C_mul]
    exact congrArg C (by decide : (3 : F) * (3 : F)⁻¹ = 1)
  have hB : B = C (3 : F)⁻¹ * H^(2-i) := by
    apply mul_left_cancel₀ hn
    calc
      A * B = H^2 := prod
      _ = H^(i + (2-i)) := by rw [show i + (2-i) = 2 by omega]
      _ = (3 * C (3 : F)⁻¹) * (H^i * H^(2-i)) := by rw [scale, one_mul, pow_add]
      _ = A * (C (3 : F)⁻¹ * H^(2-i)) := by rw [hA]; ac_rfl
  interval_cases i
  · exact Or.inr (Or.inr ⟨by simpa using hA, by simpa using hB⟩)
  · exact Or.inl ⟨by simpa using hA, by simpa using hB⟩
  · exact Or.inr (Or.inl ⟨hA, by simpa using hB⟩)

theorem eval_add_eq_of_eval_H_eq {A B : Polynomial F} (prod : A * B = H^2)
    (ha : A.eval 3 = 3) {t t' : F} (ht : H.eval t = H.eval t') :
    (A+B).eval t = (A+B).eval t' := by
  rcases factor_options prod ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ht]

#print axioms Andreev.SampleField.H_irreducible
#print axioms Andreev.SampleField.factor_options
#print axioms Andreev.SampleField.eval_add_eq_of_eval_H_eq

end Andreev.SampleField
