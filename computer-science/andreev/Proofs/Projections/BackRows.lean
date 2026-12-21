import TwoGeometry

namespace Andreev.Two

open Finset

variable {F K X J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq K]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

namespace Geometry

variable (g : Geometry q x r)

theorem t_not_fixed (p : J × Batch X) : q.σ (g.t p) ≠ g.t p :=
  (q.partner _ (g.chosen p)).2

private theorem pair_ne_rational (i : F) (p : J × Batch X) (b : Bool) :
    (if b then q.σ (g.t p) else g.t p) ≠ algebraMap F K i := by
  intro h
  have hc := congrArg (fun z => q.σ z) h
  cases b
  · change g.t p = algebraMap F K i at h
    change q.σ (g.t p) = q.σ (algebraMap F K i) at hc
    exact g.t_not_fixed p ((hc.trans (q.σ.commutes i)).trans h.symm)
  · change q.σ (g.t p) = algebraMap F K i at h
    change q.σ (q.σ (g.t p)) = q.σ (algebraMap F K i) at hc
    rw [q.invol, q.σ.commutes] at hc
    exact g.t_not_fixed p (h.trans hc.symm)

def back : Back X J ↪ K where
  toFun
    | .inl i => algebraMap F K (g.v i)
    | .inr (p, b) => if b then q.σ (g.t p) else g.t p
  inj' := by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        exact congrArg Sum.inl (g.v.injective ((algebraMap F K).injective h))
      | inr p =>
        exact (g.pair_ne_rational (g.v i) p.1 p.2 h.symm).elim
    | inr p =>
      cases b with
      | inl i =>
        exact (g.pair_ne_rational (g.v i) p.1 p.2 h).elim
      | inr p' =>
        exact congrArg Sum.inr (g.distinct h)

def B : Finset K := univ.map g.back

theorem B_size : g.B.card = lengthBound (Fintype.card J) (Fintype.card X) := by
  rw [B, card_map, card_univ, back_size]

theorem disjoint : ∀ i ∈ g.A, algebraMap F K i ∉ g.B := by
  intro i hi h
  obtain ⟨a, _, ha⟩ := mem_map.mp h
  cases a with
  | inl j =>
    have e : g.v j = i := (algebraMap F K).injective ha
    exact g.outside j (e.symm ▸ hi)
  | inr p =>
    exact g.pair_ne_rational i p.1 p.2 ha

theorem stable : ∀ t ∈ g.B, q.σ t ∈ g.B := by
  intro t ht
  obtain ⟨a, _, rfl⟩ := mem_map.mp ht
  cases a with
  | inl i =>
    change q.σ (algebraMap F K (g.v i)) ∈ g.B
    rw [q.σ.commutes]
    exact mem_map.mpr ⟨.inl i, mem_univ _, rfl⟩
  | inr p =>
    obtain ⟨i, b⟩ := p
    refine mem_map.mpr ⟨.inr (i, !b), mem_univ _, ?_⟩
    cases b <;> simp [back, q.invol]

end Geometry

#print axioms Geometry.t_not_fixed
#print axioms Geometry.back
#print axioms Geometry.B
#print axioms Geometry.B_size
#print axioms Geometry.disjoint
#print axioms Geometry.stable

end Andreev.Two
