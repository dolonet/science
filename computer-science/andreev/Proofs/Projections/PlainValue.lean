import PolePair

namespace Andreev.Two

open Finset Polynomial
variable {F X J : Type} [Field F] [Fintype X] [DecidableEq X]
  {x : X ↪ Option F} {r : J → Reflection F}

namespace SiteChart

variable (c : SiteChart x r) {K : Type} [Field K] [Algebra F K]

private theorem plain_ne {t : K} (nt : ∀ i, t ≠ algebraMap F K (c.site i)) :
    ((Lagrange.nodal univ c.site).map (algebraMap F K)).eval t ≠ 0 := by
  simp only [Lagrange.nodal,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,eval_prod,
    eval_sub,eval_X,eval_C]
  exact prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (nt i))

theorem sameDenom_ne {t : K} (nt : ∀ i, t ≠ algebraMap F K (c.site i)) :
    ((c.sameDenom).map (algebraMap F K)).eval t ≠ 0 := by
  rw [sameDenom,Polynomial.map_mul,eval_mul]
  exact mul_ne_zero (c.plain_ne nt) (c.plain_ne nt)

theorem sameDenom_rational {v : F} (hv : ∀ i, v ≠ c.site i) :
    c.sameDenom.eval v ≠ 0 := by
  simp only [sameDenom,eval_mul]
  have h := Lagrange.eval_nodal_not_at_node (s := univ) (v := (c.site : X → F))
    (x := v) (fun i _ => hv i)
  exact mul_ne_zero h h

private theorem plain_eq (i : X) (t : K) :
    ((Lagrange.nodal univ c.site).map (algebraMap F K)).eval t =
      (t - algebraMap F K (c.site i)) *
        ((Lagrange.nodal (univ.erase i) c.site).map (algebraMap F K)).eval t := by
  rw [Lagrange.nodal_eq_mul_nodal_erase (mem_univ i),Polynomial.map_mul,
    Polynomial.map_sub,map_X,map_C,eval_mul,eval_sub,eval_X,eval_C]

theorem sameValue (i y : X) {t : K} (nt : ∀ h, t ≠ algebraMap F K (c.site h)) :
    (c.sameNum i y).eval₂ (algebraMap F K) t / (c.sameDenom.map (algebraMap F K)).eval t =
      ((t - algebraMap F K (c.site i)) * (t - algebraMap F K (c.site y)))⁻¹ := by
  apply (div_eq_iff (c.sameDenom_ne nt)).mpr
  rw [← eval_map,sameNum,sameDenom,Polynomial.map_mul,Polynomial.map_mul,eval_mul,eval_mul]
  conv_rhs =>
    arg 2
    lhs
    rw [c.plain_eq i]
  conv_rhs =>
    arg 2
    rhs
    rw [c.plain_eq y]
  rw [mul_mul_mul_comm (t - _ : K) _ (t - _ : K),
    inv_mul_cancel_left₀ (mul_ne_zero (sub_ne_zero.mpr (nt i)) (sub_ne_zero.mpr (nt y)))]

end SiteChart

#print axioms SiteChart.sameDenom_ne
#print axioms SiteChart.sameDenom_rational
#print axioms SiteChart.sameValue

end Andreev.Two
