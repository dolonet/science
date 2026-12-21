import RationalEntry
import PoleDegree
import PlainValue
import RationalTrace

namespace Andreev.Two

open Finset Polynomial DG29.TransferBasis

variable {F K X J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq F] [DecidableEq K] [DecidableEq X]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

theorem Geometry.plain_choice (g : Geometry q x r) (v : J × Batch X → F) :
    ∃ u : Batch X → F, ∀ i y : X,
      (∑ a : Batch X, g.plain (g.vK a) * algebraMap F K (u a) * g.frac i y (g.vK a) (g.vK a)) +
        (∑ p : J × Batch X, algebraMap F K (q.tr (g.plain (g.t p) * algebraMap F K (v p) *
           g.frac i y (g.t p) (g.t p)))) = 0 := by
  classical
  choose b hb hbMap using g.rational_scale
  let Q := g.chart.sameDenom
  have hv (a : Batch X) (i : X) : g.v a ≠ g.chart.site i :=
    fun h => g.outside a (h.symm ▸ g.sites i)
  have hQ (a : Batch X) : Q.eval (g.v a) ≠ 0 :=
    g.chart.sameDenom_rational (hv a)
  let L : degreeLT F (2 * Fintype.card X) →ₗ[F] F :=
    -(∑ p : J × Batch X, q.tr.comp
      ((LinearMap.mulLeft F (g.plain (g.t p) * algebraMap F K (v p))).comp
        (fractionEvaluation (Q.map (algebraMap F K)) (g.t p))))
  obtain ⟨u, hu⟩ := rational_functional Q g.v hQ b hb L
  refine ⟨u, fun i y => ?_⟩
  let U : degreeLT F (2 * Fintype.card X) :=
    ⟨g.chart.sameNum i y, g.chart.sameNum_lt i y⟩
  have evalFrac {t : K} (ht : ∀ h, t ≠ algebraMap F K (g.chart.site h)) :
      fractionEvaluation (Q.map (algebraMap F K)) t U = g.frac i y t t := by
    rw [fractionEvaluation_apply]
    exact g.chart.sameValue i y ht
  have evalV (a : Batch X) :
      algebraMap F K (fractionEvaluation Q (g.v a) U) = g.frac i y (g.vK a) (g.vK a) := by
    rw [lift_fraction]
    exact evalFrac (fun h => fun e => hv a h ((algebraMap F K).injective e))
  have evalT (p : J × Batch X) :
      fractionEvaluation (Q.map (algebraMap F K)) (g.t p) U = g.frac i y (g.t p) (g.t p) :=
    evalFrac fun h => g.t_not_base p (g.chart.site h)
  have h := congrArg (algebraMap F K) (hu U)
  simp only [L, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, evalT, map_neg, map_sum, map_mul, hbMap, evalV] at h
  rw [h, add_left_neg]

#print axioms Andreev.Two.Geometry.plain_choice

end Andreev.Two
