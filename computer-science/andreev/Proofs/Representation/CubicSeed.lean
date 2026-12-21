import CubicFiber

namespace Andreev.Routing

abbrev Seed (K : Type) := K × K × K × K

/-- Evaluate the cubic with the seed's coordinates as its coefficients. -/
def label {K : Type} [Field K] (s : Seed K) (x : K) : K :=
  s.1 + s.2.1 * x + s.2.2.1 * x ^ 2 + s.2.2.2 * x ^ 3

/-- Two distinct evaluations determine the constant and linear coefficients
when the quadratic and cubic coefficients are fixed. -/
theorem pair_inj {K : Type} [Field K] {a b : K} (hab : a ≠ b) :
    Function.Injective (fun s : Seed K => ((label s a, label s b), s.2.2)) := by
  intro s t h
  have ha := congrArg (fun p : (K × K) × (K × K) => p.1.1) h
  have hb := congrArg (fun p : (K × K) × (K × K) => p.1.2) h
  have hhigh : s.2.2 = t.2.2 :=
    congrArg (fun p : (K × K) × (K × K) => p.2) h
  have h₂ : s.2.2.1 = t.2.2.1 := congrArg Prod.fst hhigh
  have h₃ : s.2.2.2 = t.2.2.2 := congrArg Prod.snd hhigh
  simp only [label, h₂, h₃] at ha hb
  have hdiff : (s.2.1 - t.2.1) * (a - b) = 0 := by
    linear_combination ha - hb
  have h₁ : s.2.1 = t.2.1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hab))
  have h₀ : s.1 = t.1 := by
    rw [h₁] at ha
    linear_combination ha
  exact Prod.ext h₀ (Prod.ext h₁ hhigh)

open Polynomial

private noncomputable def seedPolynomial {K : Type} [Field K] (s : Seed K) : K[X] :=
  C s.1 + C s.2.1 * X + C s.2.2.1 * X ^ 2 + C s.2.2.2 * X ^ 3

private theorem seedPolynomial_degree {K : Type} [Field K] (s : Seed K) :
    (seedPolynomial s).natDegree ≤ 3 := by
  unfold seedPolynomial
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le ?_ ?_) ?_) ?_
  · simp
  · simpa only [pow_one] using (natDegree_C_mul_X_pow_le s.2.1 1).trans (by decide : 1 ≤ 3)
  · exact (natDegree_C_mul_X_pow_le s.2.2.1 2).trans (by decide)
  · exact natDegree_C_mul_X_pow_le s.2.2.2 3

/-- Four distinct evaluations determine the entire cubic seed. -/
theorem four_inj {K : Type} [Field K] {a b c d : K}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective (fun s : Seed K => ((label s a, label s b), (label s c, label s d))) := by
  classical
  intro s t h
  have ha : label s a = label t a := congrArg (fun p => p.1.1) h
  have hb : label s b = label t b := congrArg (fun p => p.1.2) h
  have hc : label s c = label t c := congrArg (fun p => p.2.1) h
  have hd : label s d = label t d := congrArg (fun p => p.2.2) h
  let P := seedPolynomial s - seedPolynomial t
  have hP : P.natDegree ≤ 3 := by
    simpa only [max_self] using natDegree_sub_le_of_le
      (seedPolynomial_degree s) (seedPolynomial_degree t)
  let points : Finset K := {a, b, c, d}
  have hcard : points.card = 4 := by
    simp [points, hab, hac, had, hbc, hbd, hcd]
  have hroot (x : K) (hx : x ∈ points) : P.eval x = 0 := by
    simp only [points, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [P, eval_sub, seedPolynomial, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    apply sub_eq_zero.mpr
    change label s x = label t x
    rcases hx with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have heq : seedPolynomial s = seedPolynomial t := by
    by_contra hn
    have hne : P ≠ 0 := sub_ne_zero.mpr hn
    have hle : points.card ≤ P.natDegree :=
      card_le_degree_of_subset_roots (fun x hx =>
        (mem_roots hne).mpr (hroot x (Finset.mem_def.mpr hx)))
    rw [hcard] at hle
    omega
  have h₀ : s.1 = t.1 := by
    simpa [seedPolynomial, coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow] using
      congrArg (fun p : K[X] => p.coeff 0) heq
  have h₁ : s.2.1 = t.2.1 := by
    simpa [seedPolynomial, coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow] using
      congrArg (fun p : K[X] => p.coeff 1) heq
  have h₂ : s.2.2.1 = t.2.2.1 := by
    simpa [seedPolynomial, coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow] using
      congrArg (fun p : K[X] => p.coeff 2) heq
  have h₃ : s.2.2.2 = t.2.2.2 := by
    simpa [seedPolynomial, coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow] using
      congrArg (fun p : K[X] => p.coeff 3) heq
  exact Prod.ext h₀ (Prod.ext h₁ (Prod.ext h₂ h₃))

#print axioms pair_inj
#print axioms four_inj

end Andreev.Routing
