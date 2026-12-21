import LineSettings

namespace Andreev.Two

open Polynomial

variable {F K X J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq F] [DecidableEq K]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

namespace Settings

variable (s : Settings q X J) (g : Geometry q x r)

noncomputable def joined (f p : Polynomial F) : Polynomial K :=
  p.map (algebraMap F K) + C s.β * f.map (algebraMap F K)

theorem at_rational (f p : Polynomial F) (z : F) :
    (s.joined f p).eval (algebraMap F K z) =
    algebraMap F K (p.eval z) + s.β * algebraMap F K (f.eval z) := by
  simp only [joined,eval_add,eval_mul,eval_C,eval_map,eval₂_hom]

noncomputable def reader (i : X) : K ≃ₗ[F] F × F :=
  q.readAt s.moved (nodalSlope_ne_zero g.A (g.chart.site i)) (g.scale_ne i)

theorem reader_at (f p : Polynomial F) (i : X) :
    s.reader g i ((s.joined f p).eval (algebraMap F K (g.chart.site i))) =
      (f.eval (g.chart.site i) / nodalSlope g.A (g.chart.site i),
       p.eval (g.chart.site i) / g.scale i) := by
  rw [s.at_rational,reader,q.readAt_apply]

theorem extra_at (f p : Polynomial F) (u : F) :
    q.lineTest s.moved 1 ((s.joined f p).eval (algebraMap F K u)) = 0 ↔
      f.eval u = 0 := by
  rw [s.at_rational]
  change (q.coords s.moved ((1:K)⁻¹ * _)).1 = 0 ↔ _
  rw [inv_one,one_mul,q.coordinates]

theorem first_iff {a : X → F} {f p : Polynomial F} (hf : f ∈ degreeLT F g.A.card) :
    ((∀ i, (s.reader g i ((s.joined f p).eval (algebraMap F K (g.chart.site i)))).1 = a i) ∧
     ∀ u ∈ g.A, (∀ i, g.chart.site i ≠ u) →
       q.lineTest s.moved 1 ((s.joined f p).eval (algebraMap F K u)) = 0) ↔
      g.FirstFit a f := by
  simp only [s.reader_at, s.extra_at, Geometry.FirstFit, hf, true_and]
  refine and_congr_left fun _ => forall_congr' fun i => ?_
  rw [div_eq_iff (nodalSlope_ne_zero g.A _), mul_comm]

end Settings

#print axioms Settings.at_rational
#print axioms Settings.reader_at
#print axioms Settings.extra_at
#print axioms Settings.first_iff

end Andreev.Two
