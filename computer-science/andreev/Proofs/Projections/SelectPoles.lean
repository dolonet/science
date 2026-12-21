import PolePair

namespace Andreev.Two

open Finset Polynomial
variable {F X J : Type} [Field F] [Fintype X] [DecidableEq X]
  {x : X ↪ Option F} {r : J → Reflection F}

private theorem eval_nodal_erase_ne_zero_iff (v : X → F)
    (hv : Function.Injective v) (s i : X) :
    (Lagrange.nodal (univ.erase i) v).eval (v s) ≠ 0 ↔ s = i := by
  rw [Lagrange.eval_nodal, Finset.prod_ne_zero_iff]
  simp only [mem_erase, mem_univ, and_true, sub_ne_zero]
  exact ⟨fun h => by_contra fun hsi => h s hsi rfl, fun h _ hki hsk => hki ((hv hsk).symm.trans h)⟩

theorem SiteChart.selects (c : SiteChart x r) (j : J) (i y s z : X)
    (link : c.image j s = c.site z) :
    (c.numerator j i y).eval (c.site s) ≠ 0 ↔ s = i ∧ z = y := by
  have hits := c.hits j s
  rw [link] at hits
  have back := (c.flip j).symm hits
  have image := (c.flip j).unique (c.hits j z) back
  have hnum := (c.flip j).nonpole hits
  have hden := (c.flip j).nonpole (c.hits j y)
  have hfactor : (c.factor j y).eval (c.site s) ≠ 0 := by
    simp only [SiteChart.factor, eval_mul, eval_sub, eval_C, eval_X]
    exact mul_ne_zero hnum (inv_ne_zero (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hden))))
  simp only [SiteChart.numerator, eval_mul]
  rw [mul_ne_zero_iff, and_iff_left hfactor, mul_ne_zero_iff]
  rw [eval_nodal_erase_ne_zero_iff _ c.site.injective, ← image,
    eval_nodal_erase_ne_zero_iff _ (c.injective j)]

theorem SiteChart.pole_functional [DecidableEq F] (c : SiteChart x r) (j : J) (w : X → F) :
    ∃ L : Polynomial F →ₗ[F] F, ∀ i y, L (c.numerator j i y) =
      if (r j).act (x i) = x y then w i else 0 := by
  let weight (p : X × X) : F :=
    if c.image j p.1 = c.site p.2 then
      w p.1 / (c.numerator j p.1 p.2).eval (c.site p.1)
    else 0
  refine ⟨∑ p : X × X, weight p • (aeval (c.site p.1)).toLinearMap, ?_⟩
  intro i y
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  change (∑ p : X × X, weight p * (c.numerator j i y).eval (c.site p.1)) = _
  rw [Finset.sum_eq_single (i, y)]
  · change weight (i, y) * (c.numerator j i y).eval (c.site i) = _
    by_cases h : c.image j i = c.site y
    · rw [if_pos ((c.link j i y).mp h)]
      simp only [weight, Prod.fst, Prod.snd, if_pos h]
      exact div_mul_cancel₀ _ ((c.selects j i y i y h).mpr ⟨rfl, rfl⟩)
    · simp [weight, h, mt (c.link j i y).mpr h]
  · intro p _ hp
    by_cases h : c.image j p.1 = c.site p.2
    · have hzero : (c.numerator j i y).eval (c.site p.1) = 0 := by
        by_contra hne
        obtain ⟨h₁, h₂⟩ := (c.selects j i y p.1 p.2 h).mp hne
        exact hp (Prod.ext h₁ h₂)
      rw [hzero, mul_zero]
    · simp [weight, h]
  · simp

end Andreev.Two

#print axioms Andreev.Two.SiteChart.selects
#print axioms Andreev.Two.SiteChart.pole_functional
