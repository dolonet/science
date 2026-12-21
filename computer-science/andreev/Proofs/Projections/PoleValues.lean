import PolePair

namespace Andreev.Two

open Finset Polynomial
variable {F X J : Type} [Field F] [Fintype X] [DecidableEq X]
  {x : X ↪ Option F} {r : J → Reflection F}
variable {K : Type} [Field K] [Algebra F K] {t u : K}

private theorem eval_nodal_ne (s : Finset X) (v : X → F)
    (nt : ∀ a : F, t ≠ algebraMap F K a) :
    (Lagrange.nodal s v).eval₂ (algebraMap F K) t ≠ 0 := by
  change eval₂RingHom (algebraMap F K) t (∏ i ∈ s, (Polynomial.X - C (v i))) ≠ 0
  rw [map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  change (Polynomial.X - C (v i) : Polynomial F).eval₂ (algebraMap F K) t ≠ (0 : K)
  rw [eval₂_sub, eval₂_X, eval₂_C, sub_ne_zero]
  exact nt (v i)

private theorem eval_nodal_erase (v : X → F) (i : X) :
    (Lagrange.nodal (univ : Finset X) v).eval₂ (algebraMap F K) t =
      (t - algebraMap F K (v i)) *
        (Lagrange.nodal (univ.erase i) v).eval₂ (algebraMap F K) t := by
  rw [Lagrange.nodal_eq_mul_nodal_erase (mem_univ i), eval₂_mul, eval₂_sub, eval₂_X,
    eval₂_C]

namespace SiteChart

variable (c : SiteChart x r)

theorem denominator_ne (j : J) (nt : ∀ a : F, t ≠ algebraMap F K a) :
    ((c.denominator j).map (algebraMap F K)).eval t ≠ 0 := by
  rw [eval_map, denominator, eval₂_mul]
  exact mul_ne_zero (eval_nodal_ne _ _ nt) (eval_nodal_ne _ _ nt)

private theorem factor_value (j : J) (y : X)
    (hit : ((c.flip j).map (algebraMap F K)).hits t u) :
    (u - algebraMap F K (c.site y)) *
      (c.factor j y).eval₂ (algebraMap F K) t = t - algebraMap F K (c.image j y) := by
  let e := algebraMap F K
  let f := c.flip j
  have reverseHit := f.symm (c.hits j y)
  have nonzero : e f.a - e f.c * e (c.site y) ≠ 0 := by
    rw [← map_mul, ← map_sub]
    apply (_root_.map_ne_zero e).mpr
    rw [← neg_sub]
    exact neg_ne_zero.mpr (f.nonpole (c.hits j y))
  have reverseEq : e f.a * e (c.image j y) + e f.b =
      (e f.c * e (c.image j y) - e f.a) * e (c.site y) := by
    unfold Reflection.hits at reverseHit
    simpa only [map_add, map_sub, map_mul, e] using congrArg e reverseHit
  change e f.a * t + e f.b = (e f.c * t - e f.a) * u at hit
  rw [factor, eval₂_mul, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_C, eval₂_C]
  change (u - e (c.site y)) * ((e f.c * t - e f.a) *
    e ((f.a - f.c * c.site y)⁻¹)) = t - e (c.image j y)
  rw [map_inv₀, map_sub, map_mul, ← mul_assoc, ← div_eq_mul_inv]
  apply (div_eq_iff nonzero).mpr
  linear_combination reverseEq - hit

theorem pole_value (j : J) (i y : X)
    (nt : ∀ a : F, t ≠ algebraMap F K a)
    (hit : ((c.flip j).map (algebraMap F K)).hits t u) :
    (c.numerator j i y).eval₂ (algebraMap F K) t /
        ((c.denominator j).map (algebraMap F K)).eval t =
      ((t - algebraMap F K (c.site i)) * (u - algebraMap F K (c.site y)))⁻¹ := by
  have cross := c.factor_value j y hit
  have hden := c.denominator_ne j nt
  have crossMul :
      (c.numerator j i y).eval₂ (algebraMap F K) t *
        ((t - algebraMap F K (c.site i)) * (u - algebraMap F K (c.site y))) =
      ((c.denominator j).map (algebraMap F K)).eval t := by
    rw [numerator, eval_map, denominator, eval₂_mul, eval₂_mul, eval₂_mul,
      eval_nodal_erase _ i, eval_nodal_erase _ y, ← cross]
    ring
  apply eq_inv_of_mul_eq_one_left
  rw [div_mul_eq_mul_div, crossMul, div_self hden]

end SiteChart

#print axioms Andreev.Two.SiteChart.denominator_ne
#print axioms Andreev.Two.SiteChart.pole_value

end Andreev.Two
