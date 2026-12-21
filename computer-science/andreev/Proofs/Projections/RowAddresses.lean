import BackRows

namespace Andreev.Two

open Finset

variable {F K X J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq K]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

namespace Geometry

variable (g : Geometry q x r)

abbrev Extra := {u : F // u ∈ g.A ∧ ∀ i, g.chart.site i ≠ u}
abbrev Aux := g.Extra ⊕ Back X J

noncomputable def auxFinite : Fintype g.Aux := Fintype.ofFinite _

private noncomputable def front : X ⊕ g.Extra ≃ ↥g.A := by
  let f : X ⊕ g.Extra → ↥g.A
    | .inl i => ⟨g.chart.site i, g.sites i⟩
    | .inr u => ⟨u.val, u.prop.1⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have e := congrArg Subtype.val h
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (g.chart.site.injective e)
      | inr u => exact (u.prop.2 i e).elim
    | inr u =>
      cases b with
      | inl i => exact (u.prop.2 i e.symm).elim
      | inr v => exact congrArg Sum.inr (Subtype.ext e)
  · intro u
    by_cases h : ∃ i, g.chart.site i = u.val
    · obtain ⟨i, hi⟩ := h
      exact ⟨.inl i, Subtype.ext hi⟩
    · exact ⟨.inr ⟨u.val, u.prop, fun i e => h ⟨i, e⟩⟩, rfl⟩

private noncomputable def equivMap {α β : Type} (s : Finset α) (e : α ↪ β) :
    ↥s ≃ ↥(s.map e) :=
  Equiv.ofBijective (fun a => ⟨e a, mem_map.mpr ⟨a, a.prop, rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)),
      fun b => by
        obtain ⟨a, ha, hab⟩ := mem_map.mp b.prop
        exact ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩

private def fieldEmbed : F ↪ K := ⟨algebraMap F K, (algebraMap F K).injective⟩

def T : Finset K := (g.A.map fieldEmbed) ∪ g.B

private theorem nodes_disjoint : Disjoint (g.A.map fieldEmbed) g.B := by
  apply Finset.disjoint_left.mpr
  intro _ hz
  obtain ⟨u, hu, rfl⟩ := mem_map.mp hz
  exact g.disjoint u hu

theorem T_size : g.T.card = 2 * g.A.card := by
  rw [T, card_union_of_disjoint g.nodes_disjoint, card_map, g.B_size, ← g.size, two_mul]

noncomputable def address : X ⊕ g.Aux ≃ ↥g.T :=
  let a := g.front.trans (equivMap g.A fieldEmbed)
  let b := (Equiv.subtypeUnivEquiv (mem_univ (α := Back X J))).symm.trans
    (equivMap univ g.back)
  (Equiv.sumAssoc X g.Extra (Back X J)).symm.trans
    ((Equiv.sumCongr a b).trans (Equiv.Finset.union _ _ g.nodes_disjoint))

theorem addr_site (i : X) :
    (g.address (.inl i)).val = algebraMap F K (g.chart.site i) := rfl

theorem addr_extra (u : g.Extra) :
    (g.address (.inr (.inl u))).val = algebraMap F K u.val := rfl

theorem addr_back (b : Back X J) :
    (g.address (.inr (.inr b))).val = g.back b := rfl

end Geometry

#print axioms Geometry.Extra
#print axioms Geometry.Aux
#print axioms Geometry.auxFinite
#print axioms Geometry.T
#print axioms Geometry.T_size
#print axioms Geometry.address
#print axioms Geometry.addr_site
#print axioms Geometry.addr_extra
#print axioms Geometry.addr_back

end Andreev.Two
