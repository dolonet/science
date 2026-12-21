import RelativeSum

open scoped BigOperators
open Polynomial DG29.TransferBasis

namespace Andreev.Two

variable {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]

private noncomputable def traceEvaluation (q : SquareField F K) {n : ℕ}
    (Q : Polynomial K) (t a : K) : ↥(degreeLT F n) →ₗ[F] F :=
  q.tr.comp ((Algebra.lmul F K a).comp (fractionEvaluation Q t))

@[simp] private theorem traceEvaluation_apply (q : SquareField F K) {n : ℕ}
    (Q : Polynomial K) (t a : K) (U : ↥(degreeLT F n)) :
    traceEvaluation q Q t a U = q.tr (a * fractionEvaluation Q t U) := rfl

/-- Two directions suffice to prescribe the trace functional at distinct nonpoles. -/
theorem SquareField.realize_trace (q : SquareField F K) {β : K} (hβ : q.σ β ≠ β)
    {n : ℕ} (Q : Polynomial K) (t : Fin n ↪ K) (hQ : ∀ i, Q.eval (t i) ≠ 0)
    (b : Fin n → K) (hb : ∀ i, b i ≠ 0) :
    ∃ d : Fin n → K, (∀ i, d i ≠ 0) ∧ (∀ i, d i = 1 ∨ d i = β ∨ d i = 1 + β) ∧
    ∀ L : ↥(degreeLT F n) →ₗ[F] F, ∃ w : Fin n → F, ∀ U : ↥(degreeLT F n),
      ∑ i, q.tr (b i * (q.σ β + algebraMap F K (w i)) * (d i / q.σ (d i)) *
        fractionEvaluation Q (t i) U) = L U := by
  classical
  obtain ⟨α, hα, hα₀, hαm, hαt⟩ := q.good_shift hβ
  let r := α / q.σ α
  let L₀ (i : Fin n) : ↥(degreeLT F n) →ₗ[F] F := traceEvaluation q Q (t i) (b i)
  let L₁ (i : Fin n) : ↥(degreeLT F n) →ₗ[F] F := traceEvaluation q Q (t i) (b i * r)
  let C (s : Fin n → Bool) : ↥(degreeLT F n) →ₗ[F] F :=
    ∑ i, traceEvaluation q Q (t i) (b i * q.σ β * (if s i then r else 1))
  have hr : r ≠ q.σ r := q.ratio hαm hαt
  choose c e he using fun i => evaluationCombination q.σ q.tr q.tr_eq (hb i) hr
  let basis := monomialBasis (F := F) n
  have hrows (i j : Fin n) : fractionEvaluation Q (t i) (basis j) =
      c i * algebraMap F K (L₀ i (basis j)) + e i * algebraMap F K (L₁ i (basis j)) := by
    simpa only [L₀, L₁, traceEvaluation_apply] using he i (fractionEvaluation Q (t i) (basis j))
  let M : Matrix (Fin n) (Fin n) K := fun i j => fractionEvaluation Q (t i) (basis j)
  have hM : M.det ≠ 0 := fractionEvaluation_det (F := F) Q t hQ
  have hM_classical : @Matrix.det (Fin n) (Classical.decEq _) _ K _ M ≠ 0 := by
    rw [Subsingleton.elim (Classical.decEq (Fin n)) (inferInstance : DecidableEq (Fin n))]
    exact hM
  obtain ⟨s, hs⟩ := realizeFunctional (algebraMap F K) basis L₀ L₁ M c e hrows hM_classical C
  let d : Fin n → K := fun i => if s i then α else 1
  refine ⟨d, ?_, ?_, ?_⟩
  · intro i
    cases h : s i <;> simp [d, h, hα₀]
  · intro i
    cases h : s i
    · exact Or.inl (by simp [d, h])
    · exact Or.inr (by simpa [d, h] using hα)
  intro L
  obtain ⟨w, hw, _⟩ := hs L
  refine ⟨w, ?_⟩
  intro U
  have hratio (i : Fin n) : d i / q.σ (d i) = (if s i then r else 1) := by
    cases h : s i <;> simp [d, h, r]
  rw [← LinearMap.congr_fun hw U]
  simp only [hratio, LinearMap.add_apply, LinearMap.sum_apply, C,
    traceEvaluation_apply, LinearMap.smul_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hwhich : (if s i then L₁ i else L₀ i) U =
      q.tr ((b i * (if s i then r else 1)) * fractionEvaluation Q (t i) U) := by
    cases h : s i <;> simp [h, L₀, L₁]
  rw [hwhich, ← _root_.map_smul q.tr, ← _root_.map_add q.tr]
  congr 1
  simp only [Algebra.smul_def]
  ring

end Andreev.Two

#print axioms Andreev.Two.SquareField.realize_trace
