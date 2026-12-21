import TimedFactors

namespace Andreev.Two

open Finset Polynomial DG29.TransferBasis

variable {F K X J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq F] [DecidableEq K] [DecidableEq X]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

noncomputable def Geometry.crossMatrix (g : Geometry q x r) (α : K) (j : J) :
    Matrix (X × X) (Batch X) K :=
  fun p a => g.bent (j,a) * (g.pairDirection α j a / q.σ (g.pairDirection α j a)) *
    g.frac p.1 p.2 (g.t (j,a)) (q.σ (g.t (j,a)))

noncomputable def Geometry.crossRhs (g : Geometry q x r) (w : X → J → F)
    (j : J) (p : X × X) : F :=
  if g.chart.image j p.1 = g.chart.site p.2 then w p.1 j else 0

theorem Geometry.cross_iff (g : Geometry q x r) (α β : K) (w : X → J → F)
    (j : J) (v : Batch X → F) :
    (∀ p : X × X, (∑ a, q.tr ((q.σ β + algebraMap F K (v a)) * g.crossMatrix α j p a)) =
      g.crossRhs w j p) ↔ ∀ i y : X,
      (∑ a : Batch X, q.tr (g.bent (j,a) * (q.σ β + algebraMap F K (v a)) *
        (g.pairDirection α j a / q.σ (g.pairDirection α j a)) *
        g.frac i y (g.t (j,a)) (q.σ (g.t (j,a))))) =
          if (r j).act (x i) = x y then w i j else 0 := by
  have row (i y : X) (a : Batch X) :
      (q.σ β + algebraMap F K (v a)) * g.crossMatrix α j (i,y) a =
        g.bent (j,a) * (q.σ β + algebraMap F K (v a)) *
          (g.pairDirection α j a / q.σ (g.pairDirection α j a)) *
          g.frac i y (g.t (j,a)) (q.σ (g.t (j,a))) := by
    unfold Geometry.crossMatrix
    ring
  constructor
  · intro h i y
    simpa only [row, Geometry.crossRhs, g.chart.link] using h (i,y)
  · rintro h ⟨i,y⟩
    simpa only [row, Geometry.crossRhs, g.chart.link] using h i y

theorem Geometry.cross_consistent (g : Geometry q x r) {α : K} (hm : q.σ α ≠ α)
    (ht : α + q.σ α ≠ 0) (β : K) (w : X → J → F) (j : J) :
    ∃ v : Batch X → F, ∀ p : X × X,
      (∑ a, q.tr ((q.σ β + algebraMap F K (v a)) * g.crossMatrix α j p a)) =
        g.crossRhs w j p := by
  obtain ⟨v, hv⟩ := g.fixed_cross hm ht β w j
  exact ⟨v, (g.cross_iff α β w j v).mpr hv⟩

#print axioms Andreev.Two.Geometry.crossMatrix
#print axioms Andreev.Two.Geometry.crossRhs
#print axioms Andreev.Two.Geometry.cross_iff
#print axioms Andreev.Two.Geometry.cross_consistent

end Andreev.Two
