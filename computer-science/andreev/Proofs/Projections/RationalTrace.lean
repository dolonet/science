import RelativeSum

open scoped BigOperators Classical
open Polynomial DG29.TransferBasis

namespace Andreev.Two

/-- Weighted evaluations at distinct nonpoles realize every linear functional. -/
theorem rational_functional {F : Type} [Field F] {n : ℕ} (Q : Polynomial F)
    (v : Fin n ↪ F) (hQ : ∀ i, Q.eval (v i) ≠ 0)
    (b : Fin n → F) (hb : ∀ i, b i ≠ 0) (L : ↥(degreeLT F n) →ₗ[F] F) :
    ∃ w : Fin n → F, ∀ U : ↥(degreeLT F n),
      ∑ i, b i * w i * fractionEvaluation Q (v i) U = L U := by
  let evals (i : Fin n) : ↥(degreeLT F n) →ₗ[F] F := fractionEvaluation Q (v i)
  let basis : Basis (Fin n) F ↥(degreeLT F n) := monomialBasis n
  let M : Matrix (Fin n) (Fin n) F := fun i j => evals i (basis j)
  -- Match the decision procedure used by the generic realization theorem.
  have hM : @Matrix.det _ (fun _ _ => Classical.propDecidable _) _ F _ M ≠ 0 := by
    rw [show (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n
      from Subsingleton.elim _ _]
    exact fractionEvaluation_det (F := F) Q v hQ
  have hrow (i j : Fin n) :
      M i j = (1 : F) * RingHom.id F (evals i (basis j)) +
        0 * RingHom.id F (evals i (basis j)) := by
    simp only [M, RingHom.id_apply, one_mul, zero_mul, add_zero]
  let constant (_ : Fin n → Bool) : ↥(degreeLT F n) →ₗ[F] F := 0
  obtain ⟨s, hs⟩ := realizeFunctional (K := F) (ι := Fin n) (V := ↥(degreeLT F n))
    (RingHom.id F) basis evals evals M (fun _ => 1) (fun _ => 0) hrow hM constant
  obtain ⟨u, hu, _⟩ := hs L
  refine ⟨fun i => u i / b i, fun U => ?_⟩
  have he (i : Fin n) : b i * (u i / b i) = u i := by
    rw [mul_comm, div_mul_cancel₀ _ (hb i)]
  simpa only [constant, LinearMap.add_apply, LinearMap.zero_apply, zero_add, ite_self,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    evals, he] using LinearMap.congr_fun hu U

/-- Rational evaluation commutes with extension of scalars. -/
theorem lift_fraction {F K : Type} [Field F] [Field K] [Algebra F K] {n : ℕ}
    (Q : Polynomial F) (v : F) (U : ↥(degreeLT F n)) :
    algebraMap F K (fractionEvaluation Q v U) =
      fractionEvaluation (Q.map (algebraMap F K)) (algebraMap F K v) U := by
  simp only [fractionEvaluation_apply]
  change algebraMap F K (U.val.eval v / Q.eval v) = _
  rw [map_div₀, eval_map, eval₂_at_apply, eval₂_at_apply]

end Andreev.Two

#print axioms Andreev.Two.rational_functional
#print axioms Andreev.Two.lift_fraction
