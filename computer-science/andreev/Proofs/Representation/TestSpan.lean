import TestColumns

namespace Andreev.Bit

open Polynomial Andreev.Trace
open scoped BigOperators

private noncomputable def testTraceLinear {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] [Algebra (ZMod p) K] (h : ℕ) : K →ₗ[ZMod p] K where
  toFun := tr p h
  map_add' x y := by
    simp only [tr, add_pow_char_pow, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [RingHom.id_apply, tr, Algebra.smul_def, mul_pow, ← map_pow,
      ZMod.pow_card_pow, Finset.mul_sum]

/-- It suffices to test the rows containing a spanning collection of trace coordinates. -/
theorem tests_of_span {K : Type} [Field K] [DecidableEq K] {p h n : ℕ} [Fact p.Prime]
    [CharP K p] [Algebra (ZMod p) K] (e : K ≃ₗ[ZMod p] (Fin h → ZMod p))
    (C M : K[X]) (D : ℕ) (ix : Fin n → K × Fin h)
    (span : Submodule.span (ZMod p) (Set.range (fun j r => testColumns e C M D r (ix j))) =
      Submodule.span (ZMod p) (Set.range (fun j r => testColumns e C M D r j))) :
    ∀ Z : K[X], Z.natDegree ≤ D →
      (Pass p h C (M * Z) ↔ ∀ x ∈ Finset.univ.image (fun i => (ix i).1),
        C.eval x ≠ 0 → tr p h (M.eval x * Z.eval x / C.eval x ^ p) = 0) := by
  intro Z hZ
  let a (r : Fin h × Fin (D + 1)) := e (Z.coeff r.2) r.1
  let b (i : Fin h) := e.symm (Pi.single i 1)
  have hcoeff (m : Fin (D + 1)) :
      ∑ i, a (i, m) • b i = Z.coeff m := by
    apply e.injective
    funext j
    simp only [map_sum, map_smul, b, LinearEquiv.apply_symm_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [a]
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · simp
  have heval (x : K) :
      Z.eval x = ∑ r : Fin h × Fin (D + 1), a r • (b r.1 * x ^ (r.2 : ℕ)) := by
    rw [Fintype.sum_prod_type_right]
    simp_rw [← smul_mul_assoc, ← Finset.sum_mul, hcoeff]
    rw [Fin.sum_univ_eq_sum_range (fun m => Z.coeff m * x ^ m)]
    have hexpand := congrArg (Polynomial.eval x)
      (Z.as_sum_range' (D + 1) (Nat.lt_succ_of_le hZ))
    simpa only [eval_finset_sum, eval_monomial] using hexpand
  let T (x : K) : K →ₗ[ZMod p] K :=
    (testTraceLinear (p := p) h).comp
      (LinearMap.mulLeft (ZMod p) (M.eval x / C.eval x ^ p))
  have hT (x z : K) : T x z = tr p h (M.eval x * z / C.eval x ^ p) := by
    change tr p h ((M.eval x / C.eval x ^ p) * z) = _
    rw [div_mul_eq_mul_div₀]
  let d : ((Fin h × Fin (D + 1)) → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := Matrix.dotProduct a
      map_add' := Matrix.dotProduct_add a
      map_smul' := fun k v => Matrix.dotProduct_smul k a v }
  have hdot (j : K × Fin h) :
      d (fun r => testColumns e C M D r j) = e (T j.1 (Z.eval j.1)) j.2 := by
    rw [heval j.1, map_sum, map_sum, Finset.sum_apply]
    change Matrix.dotProduct a _ = _
    simp only [Matrix.dotProduct, map_smul, Pi.smul_apply, smul_eq_mul]
    simp only [hT, testColumns, b]
  constructor
  · intro hp x _ hx
    simpa only [eval_mul] using hp x hx
  · intro hp x _
    have hspan :
        Submodule.span (ZMod p) (Set.range (fun j r => testColumns e C M D r (ix j))) ≤
          LinearMap.ker d := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [hdot]
      have hrow : T (ix i).1 (Z.eval (ix i).1) = 0 := by
        rw [hT]
        by_cases hC : C.eval (ix i).1 = 0
        · rw [hC, zero_pow (Fact.out : p.Prime).ne_zero, div_zero]
          exact (testTraceLinear (K := K) (p := p) h).map_zero
        · exact hp (ix i).1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) hC
      rw [hrow, map_zero]
      rfl
    have hall (i : Fin h) : e (T x (Z.eval x)) i = 0 := by
      rw [← hdot (x, i)]
      apply LinearMap.mem_ker.mp
      apply hspan
      rw [span]
      exact Submodule.subset_span (Set.mem_range_self (x, i))
    have hz : T x (Z.eval x) = 0 := by
      apply e.injective
      rw [map_zero]
      exact funext hall
    simpa only [hT, eval_mul] using hz

#print axioms tests_of_span

end Andreev.Bit
