import PlainChoice
import RationalEntry

namespace Andreev.Two

open Finset
open scoped Matrix

variable {F K X J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq F] [DecidableEq K] [DecidableEq X]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

namespace Geometry

noncomputable def localRhs (g : Geometry q x r) (v : J × Batch X → F) (p : X × X) : F :=
  -(∑ a : J × Batch X,
    q.tr (g.plain (g.t a) * algebraMap F K (v a) * g.frac p.1 p.2 (g.t a) (g.t a)))

noncomputable def plainMatrix (g : Geometry q x r) : Matrix (X × X) (Batch X) F :=
  fun p a => (g.rational_scale a).choose *
    ((g.v a - g.chart.site p.1) * (g.v a - g.chart.site p.2))⁻¹

theorem plainMatrix_apply (g : Geometry q x r) (p : X × X) (a : Batch X) :
    algebraMap F K (g.plainMatrix p a) =
      g.plain (g.vK a) * g.frac p.1 p.2 (g.vK a) (g.vK a) := by
  simp only [plainMatrix, map_mul, (g.rational_scale a).choose_spec.2, map_inv₀, map_sub,
    frac, vK, z]

theorem plain_iff (g : Geometry q x r) (v : J × Batch X → F) (u : Batch X → F) :
    g.plainMatrix *ᵥ u = g.localRhs v ↔ ∀ i y : X,
      (∑ a : Batch X, g.plain (g.vK a) * algebraMap F K (u a) * g.frac i y (g.vK a) (g.vK a)) +
        (∑ p : J × Batch X, algebraMap F K (q.tr (g.plain (g.t p) * algebraMap F K (v p) *
           g.frac i y (g.t p) (g.t p)))) = 0 := by
  have row (i y : X) :
      algebraMap F K ((g.plainMatrix *ᵥ u) (i, y)) =
        ∑ a : Batch X, g.plain (g.vK a) * algebraMap F K (u a) *
          g.frac i y (g.vK a) (g.vK a) := by
    simp only [Matrix.mulVec, Matrix.dotProduct, map_sum, map_mul, g.plainMatrix_apply,
      Prod.fst, Prod.snd]
    exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
  have row_iff (i y : X) := (algebraMap F K).injective.eq_iff
    (a := (g.plainMatrix *ᵥ u) (i, y)) (b := g.localRhs v (i, y))
  simp only [row, localRhs, map_neg, map_sum, Prod.fst, Prod.snd] at row_iff
  constructor
  · intro h i y
    exact eq_neg_iff_add_eq_zero.mp ((row_iff i y).mpr (congrFun h (i, y)))
  · intro h
    funext p
    exact (row_iff p.1 p.2).mp (eq_neg_iff_add_eq_zero.mpr (h p.1 p.2))

theorem plain_consistent (g : Geometry q x r) (v : J × Batch X → F) :
    ∃ u, g.plainMatrix *ᵥ u = g.localRhs v := by
  obtain ⟨u, h⟩ := g.plain_choice v
  exact ⟨u, (g.plain_iff v u).mpr h⟩

end Geometry

#print axioms Andreev.Two.Geometry.plainMatrix_apply
#print axioms Andreev.Two.Geometry.plain_iff
#print axioms Andreev.Two.Geometry.plain_consistent

end Andreev.Two
