import PowerValue
import DirectionDet
import Prescribe

namespace Andreev.Two

open Polynomial DG29.TransferBasis

variable {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]

/-- The selected directions work for every target. Only evaluations of the
denominator at the chosen nodes enter their computation. -/
theorem SquareField.greedy_functional (q : SquareField F K) {α : K}
    (hm : q.σ α ≠ α) (ht : α + q.σ α ≠ 0) {n : ℕ} (Q : Polynomial K)
    (t : Fin n ↪ K) (hQ : ∀ i, Q.eval (t i) ≠ 0) (b : Fin n → K)
    (hb : ∀ i, b i ≠ 0) (β : K) (L : ↥(degreeLT F n) →ₗ[F] F) :
    let d := q.directions α t (fun i => Q.eval (t i)) b
    ∃ w : Fin n → F, ∀ U : ↥(degreeLT F n),
      ∑ i, q.tr (b i * (q.σ β + algebraMap F K (w i)) * (d i / q.σ (d i)) *
        fractionEvaluation Q (t i) U) = L U := by
  intro d
  let den := fun i => Q.eval (t i)
  let r := fun i => d i / q.σ (d i)
  let form (i : Fin n) (a : K) : ↥(degreeLT F n) →ₗ[F] F :=
    q.tr.comp ((Algebra.lmul F K a).comp (fractionEvaluation Q (t i)))
  let B := monomialBasis (F := F) n
  let A (i : Fin n) := form i (b i * r i)
  let C (i : Fin n) := form i (b i * q.σ β * r i)
  have he (i j : Fin n) : fractionEvaluation Q (t i) (B j) =
      powerRows t den i j := power_value t Q i j
  have inv : (powerRows t den).det ≠ 0 := by
    have hu := fractionEvaluation_det (F := F) Q t hQ
    simpa only [B, power_value, den] using hu
  have det : Matrix.det (fun i j => A i (B j) : Matrix (Fin n) (Fin n) F) ≠ 0 := by
    change Matrix.det (fun i j => q.tr ((b i * r i) * fractionEvaluation Q (t i) (B j)) :
      Matrix (Fin n) (Fin n) F) ≠ 0
    simp only [he]
    exact q.dir_det hm ht t den b hb inv
  obtain ⟨w, hw⟩ := prescribe B A det (∑ i, C i) L
  refine ⟨w, fun U => ?_⟩
  rw [← LinearMap.congr_fun hw U]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change q.tr (b i * (q.σ β + algebraMap F K (w i)) * r i * _) =
    q.tr (b i * q.σ β * r i * fractionEvaluation Q (t i) U) +
      w i • q.tr (b i * r i * fractionEvaluation Q (t i) U)
  rw [← _root_.map_smul q.tr, ← _root_.map_add q.tr]
  congr 1
  simp only [Algebra.smul_def]
  ring

#print axioms SquareField.greedy_functional

end Andreev.Two
