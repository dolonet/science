import JumpCore
import Mathlib.RingTheory.Polynomial.Basic

namespace Andreev.Trace.Jump

open Polynomial FiniteDimensional

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]

/-- The degree cap as a vector space over the prime field. -/
abbrev Bounded (K : Type) [Field K] (p D : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] :=
  (degreeLT K (D + 1)).restrictScalars (ZMod p)

private noncomputable def traceLinear (h : ℕ) : K →ₗ[ZMod p] K where
  toFun := tr p h
  map_add' x y := by
    simp only [tr, add_pow_char_pow, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [RingHom.id_apply, tr, Algebra.smul_def, mul_pow, ← map_pow,
      ZMod.pow_card_pow, Finset.mul_sum]

/-- The simultaneous trace tests, extended by zero at the roots of the denominator. -/
noncomputable def traceTests (h D : ℕ) (C M : K[X]) : Bounded K p D →ₗ[ZMod p] (K → K) :=
  LinearMap.pi fun z =>
    let evaluate : K[X] →ₗ[K] K := (aeval z).toLinearMap
    let scale : K →ₗ[ZMod p] K := LinearMap.mulLeft (ZMod p) (M.eval z / C.eval z ^ p)
    (traceLinear h).comp
      (scale.comp ((evaluate.restrictScalars (ZMod p)).comp (Bounded K p D).subtype))

theorem traceTests_apply {h D : ℕ} {C M : K[X]} (P : Bounded K p D) (z : K) :
    traceTests h D C M P z = tr p h (M.eval z * (P : K[X]).eval z / C.eval z ^ p) := by
  change tr p h ((M.eval z / C.eval z ^ p) * (P : K[X]).eval z) = _
  rw [div_mul_eq_mul_div₀]

theorem traceTests_at_root {h D : ℕ} {C M : K[X]} (P : Bounded K p D) (z : K)
    (hz : C.eval z = 0) : traceTests h D C M P z = 0 := by
  rw [traceTests_apply, hz, zero_pow (Fact.out : p.Prime).ne_zero, div_zero]
  exact (traceLinear (K := K) (p := p) h).map_zero

theorem mem_ker_traceTests {h D : ℕ} {C M : K[X]} (P : Bounded K p D) :
    P ∈ LinearMap.ker (traceTests (p := p) h D C M) ↔ Pass p h C (M * (P : K[X])) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro test z _
    rw [eval_mul, ← traceTests_apply]
    exact congrFun test z
  · intro pass
    funext z
    by_cases hz : C.eval z = 0
    · exact traceTests_at_root P z hz
    · rw [traceTests_apply]
      simpa only [eval_mul] using pass z hz

private theorem bounded_iff (P : K[X]) (D : ℕ) :
    P ∈ Bounded K p D ↔ P.natDegree ≤ D := by
  change P ∈ degreeLT K (D + 1) ↔ _
  rw [mem_degreeLT]
  by_cases hP : P = 0
  · simp only [hP, natDegree_zero, Nat.zero_le, iff_true, degree_zero]
    exact WithBot.bot_lt_coe (D + 1)
  · exact (natDegree_lt_iff_degree_lt hP).symm.trans Nat.lt_succ_iff

private def kerEquiv {h D : ℕ} (C M : K[X]) :
    ↥(LinearMap.ker (traceTests (p := p) h D C M)) ≃
      {P : K[X] // P.natDegree ≤ D ∧ Pass p h C (M * P)} where
  toFun P := ⟨P.val.val, (bounded_iff _ _).mp P.val.property, (mem_ker_traceTests _).mp P.property⟩
  invFun P :=
    let Q : Bounded K p D := ⟨P.val, (bounded_iff _ _).mpr P.property.1⟩
    ⟨Q, (mem_ker_traceTests Q).mpr P.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype K] {T Y : Type} [Fintype T] [Fintype Y]
  [AddCommGroup Y] [Module (ZMod p) Y]

/-- Rank–nullity for the full family of tests at the lower degree cap. -/
theorem Core.rank {h D : ℕ} {x : T → K} {U : Submodule (ZMod p) (T → Y)}
    (d : Core p h D x U) (hq : Fintype.card K = p ^ h) :
    finrank (ZMod p) ↥(LinearMap.range (traceTests (p := p) h D d.C d.M)) + finrank (ZMod p) U =
      h * (D + 1) := by
  classical
  let tests := traceTests (p := p) h D d.C d.M
  let coefficients : Bounded K p D ≃ (Fin (D + 1) → K) := (degreeLTEquiv K (D + 1)).toEquiv
  letI : Fintype (Bounded K p D) := Fintype.ofEquiv _ coefficients.symm
  letI : Fintype U := Fintype.ofFinite _
  let kernelLabels : ↥(LinearMap.ker tests) ≃ U := (kerEquiv d.C d.M).trans d.encode.symm
  letI : Fintype ↥(LinearMap.ker tests) := Fintype.ofEquiv _ kernelLabels.symm
  have kernelRank : finrank (ZMod p) ↥(LinearMap.ker tests) = finrank (ZMod p) U := by
    apply (Nat.pow_right_injective (Fact.out : p.Prime).one_lt)
    have cardKernel := card_eq_pow_finrank (K := ZMod p) (V := ↥(LinearMap.ker tests))
    have cardLabels := card_eq_pow_finrank (K := ZMod p) (V := U)
    rw [ZMod.card] at cardKernel cardLabels
    exact cardKernel.symm.trans ((Fintype.card_congr kernelLabels).trans cardLabels)
  have domainRank : finrank (ZMod p) (Bounded K p D) = h * (D + 1) := by
    apply (Nat.pow_right_injective (Fact.out : p.Prime).one_lt)
    simpa only [card_eq_pow_finrank (K := ZMod p) (V := Bounded K p D), ZMod.card,
      Fintype.card_fun, Fintype.card_fin, hq, ← pow_mul] using Fintype.card_congr coefficients
  rw [← kernelRank, ← domainRank]
  exact tests.finrank_range_add_finrank_ker

#print axioms Andreev.Trace.Jump.traceTests_apply
#print axioms Andreev.Trace.Jump.traceTests_at_root
#print axioms Andreev.Trace.Jump.mem_ker_traceTests
#print axioms Andreev.Trace.Jump.Core.rank

end Andreev.Trace.Jump
