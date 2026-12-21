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

def BackFit (b : Back X J → K) (p : Polynomial F) : Prop :=
  p ∈ degreeLT F g.A.card ∧ ∀ i, (p.map (algebraMap F K)).eval (g.back i) = b i

theorem back_unique (b : Back X J → K) (hv : ∀ i, q.σ (b (.inl i)) = b (.inl i))
    (hp : ∀ i, b (.inr (i, true)) = q.σ (b (.inr (i, false)))) :
    ∃! p, g.BackFit b p := by
  let a := Function.extend g.back b (fun _ => 0)
  have ha (i : Back X J) : a (g.back i) = b i :=
    g.back.injective.extend_apply b _ i
  have hm (i : Back X J) : g.back i ∈ g.B :=
    mem_map.mpr ⟨i, mem_univ _, rfl⟩
  have hc : g.B.card = g.A.card := g.B_size.trans g.size.symm
  obtain ⟨P, ⟨hP, heval⟩, huniq⟩ := interpolate_unique g.B a
  have he (i : Back X J) : P.eval (g.back i) = b i :=
    (heval _ (hm i)).trans (ha i)
  have hconj : ∀ t ∈ g.B, P.eval (q.σ t) = q.σ (P.eval t) := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := mem_map.mp ht
    cases i with
    | inl i =>
      have h : q.σ (g.back (.inl i)) = g.back (.inl i) := q.σ.commutes _
      rw [h, he, hv]
    | inr i =>
      obtain ⟨i, u⟩ := i
      have h : q.σ (g.back (.inr (i, u))) = g.back (.inr (i, !u)) := by
        cases u <;> simp [back, q.invol]
      rw [h, he, he]
      cases u
      · exact hp i
      · simp only [Bool.not_true, hp i, q.invol]
  obtain ⟨p, hdeg, hmap⟩ := q.descend g.B g.stable P hP hconj
  refine ⟨p, ⟨hc ▸ hdeg, fun i => by rw [hmap, he]⟩, ?_⟩
  rintro f ⟨hf, hfval⟩
  apply map_injective (algebraMap F K) (algebraMap F K).injective
  rw [hmap]
  apply huniq
  constructor
  · rw [mem_degreeLT, degree_map, hc]
    exact mem_degreeLT.mp hf
  · intro t ht
    obtain ⟨i, _, rfl⟩ := mem_map.mp ht
    exact (hfval i).trans (ha i).symm

theorem back_eval {b : Back X J → K} {p : Polynomial F} (h : g.BackFit b p) (i : X) :
    algebraMap F K (p.eval (g.chart.site i)) / nodalValue g.B (algebraMap F K (g.chart.site i)) =
      ∑ t : Back X J, -b t /
        ((g.back t - algebraMap F K (g.chart.site i)) * nodalSlope g.B (g.back t)) := by
  let z := algebraMap F K (g.chart.site i)
  have hz : z ∉ g.B := g.disjoint _ (g.sites i)
  have hd : p.map (algebraMap F K) ∈ degreeLT K g.B.card := by
    rw [mem_degreeLT, degree_map, g.B_size, ← g.size]
    exact mem_degreeLT.mp h.1
  change algebraMap F K (p.eval (g.chart.site i)) / nodalValue g.B z = _
  have he : (p.map (algebraMap F K)).eval z = algebraMap F K (p.eval (g.chart.site i)) := by
    rw [eval_map, eval₂_hom]
  rw [← he, off_nodes g.B hd hz, mul_div_cancel_left₀ _ (nodalValue_ne_zero hz)]
  rw [B, sum_map]
  apply sum_congr rfl
  intro t _
  rw [h.2, ← neg_sub z (g.back t), neg_mul, div_neg, neg_div, neg_neg]

end Geometry

#print axioms Geometry.back_unique
#print axioms Geometry.back_eval

end Andreev.Two
