import BackRows
import OffNodes
import ConjugatePolynomial

namespace Andreev.Two

open Finset Polynomial
variable {F K X J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq F] [DecidableEq K]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

namespace Geometry

variable (g : Geometry q x r)

theorem conj_nodal (z : K) :
    q.σ (nodalValue g.B z) = nodalValue g.B (q.σ z) := by
  rw [nodalValue, map_prod, nodalValue]
  exact prod_nbij' q.σ q.σ g.stable g.stable (fun a _ => q.invol a)
    (fun a _ => q.invol a) (fun a _ => map_sub q.σ z a)

theorem conj_slope (z : K) :
    q.σ (nodalSlope g.B z) = nodalSlope g.B (q.σ z) := by
  rw [nodalSlope,nodalSlope,nodalValue,map_prod,nodalValue]
  refine prod_nbij' q.σ q.σ ?_ ?_ (fun a _ => q.invol a)
    (fun a _ => q.invol a) (fun a _ => map_sub q.σ z a)
  · intro a ha
    obtain ⟨h,h'⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨fun e => h (q.σ.injective e),g.stable a h'⟩
  · intro a ha
    obtain ⟨h,h'⟩ := mem_erase.mp ha
    refine mem_erase.mpr ⟨fun e => h ?_,g.stable a h'⟩
    rw [← e,q.invol]

private theorem normalization (i : X) :
    ∃ b : F, algebraMap F K b = nodalValue g.B (algebraMap F K (g.chart.site i)) :=
  q.fixed.mp (by rw [g.conj_nodal,q.σ.commutes])

noncomputable def scale (i : X) : F := (g.normalization i).choose

theorem scale_eq (i : X) :
    algebraMap F K (g.scale i) = nodalValue g.B (algebraMap F K (g.chart.site i)) :=
  (g.normalization i).choose_spec

theorem scale_ne (i : X) : g.scale i ≠ 0 := by
  apply (map_ne_zero (algebraMap F K)).mp
  rw [g.scale_eq]
  exact nodalValue_ne_zero (g.disjoint _ (g.sites i))

theorem back_mem (i : Back X J) : g.back i ∈ g.B :=
  mem_map.mpr ⟨i,mem_univ _,rfl⟩

end Geometry

#print axioms Geometry.conj_nodal
#print axioms Geometry.conj_slope
#print axioms Geometry.scale_eq
#print axioms Geometry.scale_ne
#print axioms Geometry.back_mem

end Andreev.Two
