import TwoCoefficients

namespace Andreev.Two

open Finset Polynomial
variable {F K X J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq F] [DecidableEq K]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

theorem Geometry.rational_scale (g : Geometry q x r) (u : Batch X) :
    ∃ b : F, b ≠ 0 ∧ algebraMap F K b = g.plain (g.vK u) := by
  have fixed : q.σ (g.plain (g.vK u)) = g.plain (g.vK u) := by
    simp only [Geometry.plain, Geometry.front, map_div₀, map_neg, map_prod, map_sub,
      g.conj_slope, Geometry.vK, q.σ.commutes]
  obtain ⟨b, hb⟩ := q.fixed.mp fixed
  refine ⟨b, ?_, hb⟩
  intro h
  exact g.plain_ne (g.vK_mem u) (by simpa only [h, map_zero] using hb.symm)

namespace Settings

theorem direct_entry (s : Settings q X J) (g : Geometry q x r) {a : X → F}
    {f : Polynomial F} (h : g.FirstFit a f) (i : X) (u : Batch X) :
    s.summand g f i (.inl u) =
      ∑ y, s.directTerm g i y u * algebraMap F K (a y) := by
  have eval_eq : (f.map (algebraMap F K)).eval (g.vK u) =
      algebraMap F K (f.eval (g.v u)) := by
    rw [Geometry.vK, eval_map, eval₂_hom]
  change -algebraMap F K (s.rational u * f.eval (g.v u)) /
    ((g.vK u - g.z i) * nodalSlope g.B (g.vK u)) = _
  rw [map_mul, ← eval_eq, g.first_eval h (g.vK_mem u)]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_sum, sum_mul, ← sum_neg_distrib]
  apply sum_congr rfl
  intro y _
  simp only [directTerm, Geometry.plain, Geometry.frac, Geometry.z, div_eq_mul_inv, mul_inv_rev]
  ring

end Settings

#print axioms Andreev.Two.Geometry.rational_scale
#print axioms Andreev.Two.Settings.direct_entry

end Andreev.Two
