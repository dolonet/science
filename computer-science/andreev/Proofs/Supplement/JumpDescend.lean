import JumpRank

namespace Andreev.Trace.Jump

open Polynomial FiniteDimensional

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]

/-- Pull the values back to the prime field without changing the rank. -/
theorem descend_tests [Fintype K] {h D : ℕ} (C M : K[X])
    (fixed : ∀ y : K, ∃ a : ZMod p, algebraMap (ZMod p) K a = tr p h y) :
    ∃ L : Bounded K p D →ₗ[ZMod p] (K → ZMod p),
      (∀ v i, algebraMap (ZMod p) K (L v i) = traceTests h D C M v i) ∧
        finrank (ZMod p) (LinearMap.range L) =
          finrank (ZMod p) (LinearMap.range (traceTests (p := p) h D C M)) := by
  let T := traceTests (p := p) h D C M
  let e := algebraMap (ZMod p) K
  have hex (v : Bounded K p D) (i : K) : ∃ a, e a = T v i := by
    dsimp only [T]
    rw [traceTests_apply]
    exact fixed _
  choose f hf using hex
  let L : Bounded K p D →ₗ[ZMod p] (K → ZMod p) :=
    { toFun := f
      map_add' := by
        intro a b
        funext i
        apply e.injective
        rw [hf, map_add, Pi.add_apply, Pi.add_apply, map_add, hf, hf]
      map_smul' := by
        intro a b
        funext i
        apply e.injective
        rw [hf, map_smul, Pi.smul_apply, RingHom.id_apply, Pi.smul_apply,
          smul_eq_mul, map_mul, hf]
        exact Algebra.smul_def _ _ }
  have eq (v : Bounded K p D) (i : K) : e (L v i) = T v i := hf v i
  have ker : LinearMap.ker L = LinearMap.ker T := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro a
      funext i
      rw [← eq,a,Pi.zero_apply,map_zero,Pi.zero_apply]
    · intro a
      funext i
      apply e.injective
      rw [eq,a,Pi.zero_apply,Pi.zero_apply,map_zero]
  let coefficients : Bounded K p D ≃ (Fin (D+1) → K) := (degreeLTEquiv K (D+1)).toEquiv
  letI : Fintype (Bounded K p D) := Fintype.ofEquiv _ coefficients.symm
  have hL := L.finrank_range_add_finrank_ker
  rw [ker] at hL
  exact ⟨L,eq,Nat.add_right_cancel (hL.trans T.finrank_range_add_finrank_ker.symm)⟩

#print axioms Andreev.Trace.Jump.descend_tests

end Andreev.Trace.Jump
