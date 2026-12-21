import ChartChange
import OrbitPool

namespace Andreev.Two

variable {F X J : Type} [Field F]

/-- In a suitable chart all sites and their images have finite coordinates. -/
structure SiteChart (x : X ↪ Option F) (r : J → Reflection F) where
  pole : Option F
  site : X ↪ F
  image : J → X → F
  finite : ∀ i, chart pole (x i) = some (site i)
  neighbor : ∀ j i, chart pole ((r j).act (x i)) = some (image j i)

variable {x : X ↪ Option F} {r : J → Reflection F} (c : SiteChart x r)

noncomputable def SiteChart.flip (j : J) : Reflection F := (r j).change c.pole

theorem SiteChart.hits (j : J) (i : X) :
    (c.flip j).hits (c.site i) (c.image j i) := by
  rw [← Reflection.act_some_iff, ← c.finite, ← c.neighbor]
  exact (r j).change_act _ _

theorem SiteChart.link (j : J) (i k : X) :
    c.image j i = c.site k ↔ (r j).act (x i) = x k := by
  rw [← Option.some_inj, ← c.neighbor, ← c.finite, Equiv.apply_eq_iff_eq]

theorem SiteChart.injective (j : J) : Function.Injective (c.image j) := by
  intro i k eq
  have h := (c.flip j).symm (c.hits j i)
  rw [eq] at h
  exact c.site.injective ((c.flip j).unique h ((c.flip j).symm (c.hits j k)))

private theorem finite_image (o z : Option F) (h : z ≠ o) : ∃ t, chart o z = some t := by
  cases e : chart o z with
  | none => exact (h ((chart o).injective (e.trans (chart_pole o).symm))).elim
  | some t => exact ⟨t,rfl⟩

theorem siteChart_of_pole (x : X ↪ Option F) (r : J → Reflection F) (o : Option F)
    (hx : ∀ i, x i ≠ o) (hr : ∀ j i, (r j).act (x i) ≠ o) : Nonempty (SiteChart x r) := by
  choose s hs using fun i => finite_image o (x i) (hx i)
  choose y hy using fun j i => finite_image o ((r j).act (x i)) (hr j i)
  have inj : Function.Injective s := by
    intro a b eq
    exact x.injective ((chart o).injective (by rw [hs,hs,eq]))
  exact ⟨o,⟨s,inj⟩,y,hs,hy⟩

#print axioms SiteChart.hits
#print axioms SiteChart.link
#print axioms SiteChart.injective
#print axioms siteChart_of_pole

end Andreev.Two
