import BackRows
import OffNodes
import ConjugatePolynomial

namespace Andreev.Two

open Finset Polynomial
variable {F K X J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq F] [DecidableEq K]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

namespace Geometry

variable (g : Geometry q x r)

def FirstFit (a : X → F) (f : Polynomial F) : Prop :=
  f ∈ degreeLT F g.A.card ∧
  (∀ i, f.eval (g.chart.site i) = nodalSlope g.A (g.chart.site i) * a i) ∧
  (∀ u ∈ g.A, (∀ i, g.chart.site i ≠ u) → f.eval u = 0)

noncomputable def front (z : K) : K := ∏ u ∈ g.A, (z - algebraMap F K u)

theorem first_unique (a : X → F) : ∃! f, g.FirstFit a f := by
  classical
  let values (u : F) : F :=
    if h : ∃ i, g.chart.site i = u then
      nodalSlope g.A u * a (Classical.choose h)
    else 0
  have atSite (i : X) : values (g.chart.site i) = nodalSlope g.A (g.chart.site i) * a i := by
    have hi : ∃ j, g.chart.site j = g.chart.site i := ⟨i, rfl⟩
    exact (dif_pos hi).trans (congrArg (fun j => nodalSlope g.A (g.chart.site i) * a j)
      (g.chart.site.injective (Classical.choose_spec hi)))
  have offSite (u : F) (hu : ∀ i, g.chart.site i ≠ u) : values u = 0 :=
    dif_neg fun ⟨i, hi⟩ => hu i hi
  obtain ⟨f, hf, unique⟩ := interpolate_unique g.A values
  refine ⟨f, ⟨hf.1, fun i => (hf.2 _ (g.sites i)).trans (atSite i),
    fun u hu hi => (hf.2 u hu).trans (offSite u hi)⟩, ?_⟩
  intro p hp
  refine unique p ⟨hp.1, ?_⟩
  intro u hu
  by_cases hs : ∃ i, g.chart.site i = u
  · obtain ⟨i, rfl⟩ := hs
    exact (hp.2.1 i).trans (atSite i).symm
  · have hn (i : X) : g.chart.site i ≠ u := fun h => hs ⟨i, h⟩
    exact (hp.2.2 u hu hn).trans (offSite u hn).symm

theorem first_eval {a : X → F} {f : Polynomial F} (h : g.FirstFit a f)
    {z : K} (hz : z ∈ g.B) :
    (f.map (algebraMap F K)).eval z =
      g.front z * ∑ i, algebraMap F K (a i) / (z - algebraMap F K (g.chart.site i)) := by
  let e : F ↪ K := ⟨algebraMap F K, (algebraMap F K).injective⟩
  let S := g.A.map e
  have outside : z ∉ S := by
    intro hm
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hm
    exact g.disjoint u hu hz
  have degree : f.map (algebraMap F K) ∈ degreeLT K S.card := by
    rw [mem_degreeLT, show S.card = g.A.card from card_map _, degree_map]
    exact mem_degreeLT.mp h.1
  have slope (u : F) : nodalSlope S (e u) = e (nodalSlope g.A u) := by
    simp only [nodalSlope, nodalValue, S, ← map_erase, prod_map]
    change (∏ v ∈ g.A.erase u, (algebraMap F K u - algebraMap F K v)) =
      algebraMap F K (∏ v ∈ g.A.erase u, (u - v))
    simp only [map_prod, map_sub]
  rw [off_nodes S degree outside]
  have front_eq : nodalValue S z = g.front z := by
    rw [nodalValue, show S = g.A.map e from rfl, prod_map]
    rfl
  rw [front_eq]
  congr 1
  let term (u : F) : K := (f.map (algebraMap F K)).eval (e u) /
    ((z - e u) * nodalSlope S (e u))
  change (∑ u ∈ g.A.map e, (f.map (algebraMap F K)).eval u /
    ((z - u) * nodalSlope S u)) = _
  rw [sum_map]
  change (∑ u ∈ g.A, term u) = _
  have sub : univ.map g.chart.site ⊆ g.A := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := mem_map.mp hu
    exact g.sites i
  rw [← sum_subset sub (fun u hu hn => show term u = 0 by
    have hnone (i : X) : g.chart.site i ≠ u := by
      intro hi
      exact hn (mem_map.mpr ⟨i, mem_univ _, hi⟩)
    simp only [term, eval_map, show e u = algebraMap F K u from rfl, eval₂_hom,
      h.2.2 u hu hnone, map_zero, zero_div]), sum_map]
  apply sum_congr rfl
  intro i _
  dsimp only [term]
  rw [slope]
  change (f.map (algebraMap F K)).eval (algebraMap F K (g.chart.site i)) /
    ((z - algebraMap F K (g.chart.site i)) * algebraMap F K (nodalSlope g.A (g.chart.site i))) = _
  have nonzero : algebraMap F K (nodalSlope g.A (g.chart.site i)) ≠ 0 := by
    simpa only [map_zero] using
      (algebraMap F K).injective.ne (nodalSlope_ne_zero g.A (g.chart.site i))
  rw [eval_map, eval₂_hom, h.2.1, map_mul,
    mul_comm (algebraMap F K (nodalSlope _ _)), mul_div_mul_right _ _ nonzero]

#print axioms first_unique
#print axioms first_eval

end Geometry
end Andreev.Two
