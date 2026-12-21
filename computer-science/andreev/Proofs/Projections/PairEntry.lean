import TwoCoefficients

namespace Andreev.Two

open Finset Polynomial
variable {F K X J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq F] [DecidableEq K]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

namespace Settings

theorem pair_entry (s : Settings q X J) (g : Geometry q x r) {a : X → F}
    {f : Polynomial F} (h : g.FirstFit a f) (i : X) (p : J × Batch X) :
    s.summand g f i (.inr (p,false)) + s.summand g f i (.inr (p,true)) =
      ∑ y, algebraMap F K (s.localTerm g i y p + s.crossTerm g i y p) * algebraMap F K (a y) := by
  let localCoeff (y : X) := g.plain (g.t p) * algebraMap F K (s.weight p) *
    g.frac i y (g.t p) (g.t p)
  let crossCoeff (y : X) := g.bent p * (q.σ s.β + algebraMap F K (s.weight p)) *
    (s.d p / q.σ (s.d p)) * g.frac i y (g.t p) (q.σ (g.t p))
  have conjugate : s.summand g f i (.inr (p,true)) =
      q.σ (s.summand g f i (.inr (p,false))) := by
    change -q.σ (s.orbit p _) / ((q.σ (g.t p) - g.z i) *
      nodalSlope g.B (q.σ (g.t p))) =
        q.σ (-s.orbit p _ / ((g.t p - g.z i) * nodalSlope g.B (g.t p)))
    simp only [map_div₀, map_neg, map_mul, map_sub, Geometry.z, q.σ.commutes, g.conj_slope]
  have representative : s.summand g f i (.inr (p,false)) =
      ∑ y, (localCoeff y + crossCoeff y) * algebraMap F K (a y) := by
    change -s.orbit p ((f.map (algebraMap F K)).eval (g.t p)) /
      ((g.t p - g.z i) * nodalSlope g.B (g.t p)) = _
    rw [orbit, ← q.conj_eval, g.first_eval h (g.t_mem p),
      g.first_eval h (g.stable _ (g.t_mem p))]
    simp only [div_eq_mul_inv, mul_inv_rev, mul_sum, sum_mul, neg_add, add_mul,
      ← sum_neg_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    simp only [localCoeff, crossCoeff, Geometry.z, Geometry.plain, Geometry.bent,
      Geometry.frac, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [conjugate, representative, map_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  change (localCoeff y + crossCoeff y) * algebraMap F K (a y) +
    q.σ ((localCoeff y + crossCoeff y) * algebraMap F K (a y)) =
      algebraMap F K (q.tr (localCoeff y) + q.tr (crossCoeff y)) * algebraMap F K (a y)
  simp only [map_mul, map_add, q.σ.commutes, q.tr_eq]
  ring

end Settings

#print axioms Andreev.Two.Settings.pair_entry

end Andreev.Two
