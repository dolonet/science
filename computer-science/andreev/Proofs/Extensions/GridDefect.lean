import GridInterpolate
import PrefixBasis

namespace Andreev.Lines

open Polynomial

variable {K T : Type} [Field K] [Fintype T] [DecidableEq T]

noncomputable def defect (σ : K →+* K) (a : T → K) (x : K) (i : T) : K :=
  σ (gridWeight a x i) - gridWeight a x i

/-- At fixed nodal values the failure to be fixed is a linear test of
the interpolation weights. Its dimension is at most the number of nodes. -/
theorem defect_span (σ : K →+* K) (a : T → K) (inj : Function.Injective a)
    (p : K[X]) (deg : p.natDegree < Fintype.card T)
    (fixed_nodes : ∀ i, σ (p.eval (a i)) = p.eval (a i))
    {I : Type} (b : I → K) (fixed_tests : ∀ i, σ (p.eval (b i)) = p.eval (b i))
    (x : K) (hx : defect σ a x ∈ Submodule.span K (Set.range (fun i => defect σ a (b i)))) :
    σ (p.eval x) = p.eval x := by
  let v (i : T) := p.eval (a i)
  let d : (T → K) →ₗ[K] K :=
    { toFun := Matrix.dotProduct v
      map_add' := Matrix.dotProduct_add v
      map_smul' := fun c w => Matrix.dotProduct_smul c v w }
  have eq (z : K) : d (defect σ a z) = σ (p.eval z) - p.eval z := by
    rw [grid_eval a inj p deg z, map_sum, ← Finset.sum_sub_distrib]
    change Matrix.dotProduct v _ = _
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [v, defect]
    rw [map_mul, fixed_nodes]
    ring
  have bound : Submodule.span K (Set.range (fun i => defect σ a (b i))) ≤ LinearMap.ker d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr ((eq _).trans (sub_eq_zero.mpr (fixed_tests i)))
  exact sub_eq_zero.mp ((eq _).symm.trans (LinearMap.mem_ker.mp (bound hx)))

#print axioms defect_span

end Andreev.Lines
