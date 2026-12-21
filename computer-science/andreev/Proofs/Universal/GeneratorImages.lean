import SolveTime
import TraceControlsLinear

namespace Andreev.Two

open Andreev.Bit Matrix

variable {K V C R : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype C]

noncomputable def synthesize (K : Type) [Field K] [Module K V] (v : C → V) :
    (C → K) →ₗ[K] V where
  toFun z := ∑ c, z c • v c
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, Finset.smul_sum, smul_smul, RingHom.id_apply, smul_eq_mul]

theorem synthesize_surjective (v : C → V) (hv : Submodule.span K (Set.range v) = ⊤) :
    Function.Surjective (synthesize K v) := by
  intro w
  have hw : w ∈ Submodule.span K (Set.range v) := by rw [hv]; exact Submodule.mem_top
  exact (mem_span_range_iff_exists_fun K).mp hw

def generatorMatrix (v : C → V) (p : V →ₗ[K] (R → K)) : Matrix R C K :=
  fun r c => p (v c) r

theorem on_generators (v : C → V) (p : V →ₗ[K] (R → K)) (z : C → K) :
    p (synthesize K v z) = generatorMatrix v p *ᵥ z := by
  funext r
  simp [synthesize, generatorMatrix, mulVec, dotProduct, Finset.sum_apply, mul_comm]

variable [Fintype R]

theorem solve_on_generators (e : Numbering R) (f : Numbering C)
    (v : C → V) (hv : Submodule.span K (Set.range v) = ⊤)
    (p : V →ₗ[K] (R → K)) (w : V) :
    p (synthesize K v (pivotMatrix e f (generatorMatrix v p) *ᵥ p w)) = p w := by
  rw [on_generators, ← pivot_iff]
  obtain ⟨z,hz⟩ := synthesize_surjective v hv w
  exact ⟨z, (on_generators v p z).symm.trans (congrArg p hz)⟩

#print axioms synthesize_surjective
#print axioms on_generators
#print axioms solve_on_generators

end Andreev.Two
