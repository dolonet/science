import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dual
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Basic

open scoped BigOperators Classical
open Matrix

namespace DG29.TransferBasis

variable {F K ι : Type*} [Field F] [Field K] [Fintype ι]

/-- At each row, choose one of the two supplied rows over the smaller field. -/
def chosenRows (A B : Matrix ι ι F) (s : ι → Bool) : Matrix ι ι F :=
  fun i j => if s i then B i j else A i j

private theorem update_one_row (M : Matrix ι ι K) (i : ι) (a b : ι → K) (c d : K)
    (hi : M i = c • a + d • b) (hM : M.det ≠ 0) :
    (M.updateRow i a).det ≠ 0 ∨ (M.updateRow i b).det ≠ 0 := by
  by_contra! h
  have he := Matrix.updateRow_eq_self M i
  rw [hi] at he
  have hdet := congrArg Matrix.det he
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
    h.1, h.2, mul_zero, mul_zero, zero_add] at hdet
  exact hM hdet.symm

/-- An invertible matrix over the extension with each row in the span of two
specified rows over the ground field admits an invertible ground-field choice. -/
theorem selectRows (e : F →+* K) (A B : Matrix ι ι F) (M : Matrix ι ι K)
    (c d : ι → K)
    (hrow : ∀ i j, M i j = c i * e (A i j) + d i * e (B i j)) (hM : M.det ≠ 0) :
    ∃ s : ι → Bool, (chosenRows A B s).det ≠ 0 := by
  let mix (I : Finset ι) (s : ι → Bool) : Matrix ι ι K :=
    fun i j => if i ∈ I then e (chosenRows A B s i j) else M i j
  have he (I : Finset ι) : ∃ s, (mix I s).det ≠ 0 := by
    induction I using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => false, ?_⟩
      exact hM
    | @insert i I hi hI =>
      obtain ⟨s, hs⟩ := hI
      have hmix : mix I s i = c i • (fun j => e (A i j)) + d i • (fun j => e (B i j)) := by
        funext j
        simpa [mix, hi] using hrow i j
      have hstep := update_one_row (mix I s) i (fun j => e (A i j))
        (fun j => e (B i j)) (c i) (d i) hmix hs
      have hupdate (v : Bool) :
          mix (insert i I) (Function.update s i v) =
            (mix I s).updateRow i (fun j => e (if v then B i j else A i j)) := by
        ext t j
        by_cases ht : t = i
        · subst t
          simp [mix, chosenRows, Matrix.updateRow_self]
        · simp [mix, chosenRows, ht, Matrix.updateRow_ne ht, Function.update_noteq ht _ _]
      rcases hstep with hA | hB
      · refine ⟨Function.update s i false, ?_⟩
        simpa only [hupdate, Bool.false_eq_true, if_false] using hA
      · refine ⟨Function.update s i true, ?_⟩
        simpa only [hupdate, if_true] using hB
  obtain ⟨s, hs⟩ := he Finset.univ
  have hm : mix Finset.univ s = (chosenRows A B s).map e := by
    ext i j
    simp [mix]
  rw [hm] at hs
  change (e.mapMatrix (chosenRows A B s)).det ≠ 0 at hs
  rw [← e.map_det] at hs
  exact ⟨s, fun hz => hs (hz ▸ e.map_zero)⟩

/-- Equivalent formulation in terms of ground-field row independence. -/
theorem selectIndependentRows (e : F →+* K) (A B : Matrix ι ι F) (M : Matrix ι ι K)
    (c d : ι → K)
    (hrow : ∀ i j, M i j = c i * e (A i j) + d i * e (B i j))
    (hM : LinearIndependent K fun i => M i) :
    ∃ s : ι → Bool, LinearIndependent F fun i => chosenRows A B s i := by
  have hu := Matrix.linearIndependent_rows_iff_isUnit.mp hM
  have hn := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hu)
  obtain ⟨s, hs⟩ := selectRows e A B M c d hrow hn
  exact ⟨s, Matrix.linearIndependent_rows_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs))⟩

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- After selecting independent rows, subtract any selection-dependent constant term
and solve for coefficients realizing an arbitrary linear functional. -/
theorem realizeFunctional (e : F →+* K) (basis : Basis ι F V)
    (L₀ L₁ : ι → V →ₗ[F] F) (M : Matrix ι ι K) (c d : ι → K)
    (hrow : ∀ i j, M i j = c i * e (L₀ i (basis j)) + d i * e (L₁ i (basis j)))
    (hM : M.det ≠ 0) (constant : (ι → Bool) → V →ₗ[F] F) :
    ∃ s : ι → Bool, ∀ target : V →ₗ[F] F, ∃! u : ι → F,
      constant s + ∑ i, u i • (if s i then L₁ i else L₀ i) = target := by
  let A : Matrix ι ι F := fun i j => L₀ i (basis j)
  let B : Matrix ι ι F := fun i j => L₁ i (basis j)
  obtain ⟨s, hs⟩ := selectRows e A B M c d hrow hM
  let R := (chosenRows A B s)ᵀ
  have hRU : IsUnit R.det := by
    apply isUnit_iff_ne_zero.mpr
    simpa only [R, Matrix.det_transpose] using hs
  refine ⟨s, ?_⟩
  intro target
  let rhs : ι → F := fun j => (target - constant s) (basis j)
  have he (u : ι → F) : constant s + ∑ i, u i • (if s i then L₁ i else L₀ i) = target ↔
      R *ᵥ u = rhs := by
    have hentry (i j : ι) : R j i = (if s i then L₁ i else L₀ i) (basis j) := by
      by_cases h : s i = true <;> simp [R, chosenRows, A, B, h]
    constructor
    · intro h
      funext j
      have hj := LinearMap.congr_fun h (basis j)
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hj
      simp only [Matrix.mulVec, dotProduct, hentry, mul_comm, rhs, LinearMap.sub_apply]
      exact eq_sub_iff_add_eq.mpr (by rwa [add_comm])
    · intro h
      apply basis.ext
      intro j
      have hj := congrFun h j
      simp only [Matrix.mulVec, dotProduct, hentry, mul_comm, rhs, LinearMap.sub_apply] at hj
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hj, add_comm, sub_add_cancel]
  refine ⟨R⁻¹ *ᵥ rhs, (he _).mpr ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hRU, Matrix.one_mulVec]
  · intro u hu
    have h := congrArg (fun z => R⁻¹ *ᵥ z) ((he u).mp hu)
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hRU, Matrix.one_mulVec] using h

section RelativeTrace

variable [Algebra F K] (σ : K ≃ₐ[F] K) (tr : K →ₗ[F] F)
variable (htr : ∀ z, algebraMap F K (tr z) = z + σ z)

/-- The two trace forms recover the original evaluation over the extension field. -/
theorem evaluationCombination {a r : K} (ha : a ≠ 0) (hr : r ≠ σ r) :
    ∃ c d : K, ∀ z, z = c * algebraMap F K (tr (a * z)) +
      d * algebraMap F K (tr (a * r * z)) := by
  let k := a * (r - σ r)
  have hk : k ≠ 0 := mul_ne_zero ha (sub_ne_zero.mpr hr)
  refine ⟨-(σ r) / k, 1 / k, ?_⟩
  intro z
  rw [htr, htr]
  simp only [_root_.map_mul]
  field_simp [hk]
  dsimp only [k]
  ring

/-- The ratio of a trace-one element and its conjugate is outside the fixed field. -/
theorem traceOneRatio_not_fixed [CharP K 2] {b : K} (hb : b + σ b = 1) :
    b / σ b ≠ σ (b / σ b) := by
  have hb₀ : b ≠ 0 := by
    intro hz
    simp [hz] at hb
  have hσb : σ b ≠ 0 := (map_ne_zero σ).mpr hb₀
  have hbσ : b ≠ σ b := by
    intro he
    rw [← he, CharTwo.add_self_eq_zero] at hb
    exact zero_ne_one hb
  have hσ₂ : σ (σ b) = b := by
    have hh := congrArg σ hb
    rw [_root_.map_add, _root_.map_one] at hh
    exact add_left_cancel (hh.trans ((add_comm _ _).trans hb).symm)
  intro h
  rw [map_div₀ σ, hσ₂] at h
  have hh := (div_eq_div_iff hσb hb₀).mp h
  have hzero : (b - σ b) * (b + σ b) = 0 := by
    calc
      _ = b * b - σ b * σ b := by ring
      _ = 0 := sub_eq_zero.mpr hh
  rw [hb, mul_one] at hzero
  exact hbσ (sub_eq_zero.mp hzero)

private def scaleMap (a : K) : K →ₗ[F] K where
  toFun z := a * z
  map_add' := mul_add a
  map_smul' f z := by
    simp only [Algebra.smul_def, RingHom.id_apply]
    ring

private def weightedTrace (tr : K →ₗ[F] F) (e : V →ₗ[F] K) (k : K) : V →ₗ[F] F :=
  tr.comp ((scaleMap k).comp e)

@[simp] private theorem weightedTrace_apply (e : V →ₗ[F] K) (k : K) (v : V) :
    weightedTrace tr e k v = tr (k * e v) := rfl

/-- For an invertible evaluation matrix, choices between the two relative trace
forms realize every functional in the displayed formula of the manuscript. -/
theorem realizeRelativeTrace [CharP K 2] (basis : Basis ι F V)
    (points : ι → V →ₗ[F] K) (a : ι → K) (ha : ∀ i, a i ≠ 0)
    (b : K) (hb : b + σ b = 1)
    (hinv : Matrix.det (fun i j => points i (basis j) : Matrix ι ι K) ≠ 0) :
    ∃ s : ι → Bool, ∀ target : V →ₗ[F] F, ∃! u : ι → F,
      ∀ v, (∑ i, tr (a i * (b + algebraMap F K (u i)) *
        (if s i then b / σ b else 1) * points i v)) = target v := by
  classical
  let r := b / σ b
  let L₀ := fun i => weightedTrace tr (points i) (a i)
  let L₁ := fun i => weightedTrace tr (points i) (a i * r)
  let C := fun (s : ι → Bool) =>
    ∑ i, weightedTrace tr (points i) (a i * b * (if s i then r else 1))
  have hr : r ≠ σ r := traceOneRatio_not_fixed σ hb
  choose c d hc using fun i => evaluationCombination σ tr htr (ha i) hr
  have hrows (i j : ι) : points i (basis j) =
      c i * algebraMap F K (L₀ i (basis j)) + d i * algebraMap F K (L₁ i (basis j)) := by
    simpa [L₀, L₁] using hc i (points i (basis j))
  obtain ⟨s, hs⟩ := realizeFunctional (algebraMap F K) basis L₀ L₁
    (fun i j => points i (basis j)) c d hrows hinv C
  refine ⟨s, ?_⟩
  intro target
  have hpoint (u : ι → F) (v : V) :
      (C s + ∑ i, u i • (if s i then L₁ i else L₀ i)) v =
        ∑ i, tr (a i * (b + algebraMap F K (u i)) *
          (if s i then r else 1) * points i v) := by
    simp only [LinearMap.add_apply, LinearMap.sum_apply, C,
      weightedTrace_apply, LinearMap.smul_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hwhich : (if s i then L₁ i else L₀ i) v =
        tr ((a i * (if s i then r else 1)) * points i v) := by
      cases h : s i <;> simp [h, L₀, L₁]
    rw [hwhich, ← _root_.map_smul tr, ← _root_.map_add tr]
    congr 1
    simp only [Algebra.smul_def]
    ring
  obtain ⟨u, hu, huniq⟩ := hs target
  refine ⟨u, ?_, ?_⟩
  · intro v
    exact (hpoint u v).symm.trans (LinearMap.congr_fun hu v)
  · intro u' hu'
    apply huniq
    ext v
    exact (hpoint u' v).trans (hu' v)

open Polynomial

noncomputable def monomialBasis (n : ℕ) :
    Basis (Fin n) F ↥(degreeLT F n) :=
  (Pi.basisFun F (Fin n)).map (degreeLTEquiv F n).symm

private theorem monomialBasis_val (n : ℕ) (j : Fin n) :
    ((monomialBasis (F := F) n j).val : F[X]) = X ^ j.val := by
  let z : ↥(degreeLT F n) :=
    ⟨X ^ j.val, mem_degreeLT.mpr ((degree_X_pow_le _).trans_lt (WithBot.coe_lt_coe.mpr j.isLt))⟩
  have he : monomialBasis (F := F) n j = z := by
    apply (degreeLTEquiv F n).injective
    simp only [monomialBasis, Basis.map_apply, LinearEquiv.apply_symm_apply]
    funext i
    change Pi.basisFun F (Fin n) j i = (X ^ j.val : F[X]).coeff i.val
    simp [Pi.basisFun_apply, Pi.single_apply, coeff_X_pow, Fin.ext_iff, eq_comm]
  exact congrArg Subtype.val he

/-- Linear evaluation of a bounded-degree numerator divided by a fixed denominator. -/
noncomputable def fractionEvaluation {n : ℕ} (Q : K[X]) (t : K) :
    ↥(degreeLT F n) →ₗ[F] K :=
  (scaleMap ((Q.eval t)⁻¹)).comp ((aeval t).toLinearMap.comp (degreeLT F n).subtype)

@[simp] theorem fractionEvaluation_apply {n : ℕ} (Q : K[X]) (t : K) (U : ↥(degreeLT F n)) :
    fractionEvaluation Q t U = U.val.eval₂ (algebraMap F K) t / Q.eval t := by
  change (Q.eval t)⁻¹ * aeval t U.val = _
  rw [aeval_def, div_eq_mul_inv, mul_comm]

/-- At distinct nonpoles, the matrix of the evaluations on monomials is a
nonsingular Vandermonde matrix multiplied by a nonsingular diagonal matrix. -/
theorem fractionEvaluation_det {n : ℕ} (Q : K[X]) (t : Fin n ↪ K)
    (hQ : ∀ i, Q.eval (t i) ≠ 0) :
    Matrix.det (fun i j => fractionEvaluation Q (t i)
      (monomialBasis (F := F) n j) : Matrix (Fin n) (Fin n) K) ≠ 0 := by
  have he : (fun i j => fractionEvaluation Q (t i)
      (monomialBasis (F := F) n j) : Matrix (Fin n) (Fin n) K) =
      diagonal (fun i => (Q.eval (t i))⁻¹) * vandermonde t := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp [vandermonde, monomialBasis_val, eval₂_pow, eval₂_X, div_eq_mul_inv, mul_comm]
  rw [he, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => inv_ne_zero (hQ i)))
    (Matrix.det_vandermonde_ne_zero_iff.mpr t.injective)

end RelativeTrace

#print axioms selectIndependentRows
#print axioms realizeFunctional
#print axioms realizeRelativeTrace
#print axioms fractionEvaluation_det

end DG29.TransferBasis
