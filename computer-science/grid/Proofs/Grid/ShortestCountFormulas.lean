import Grid.ShortestCountDAG

namespace Grid.Isolation.Shortest
open Finset
variable {G : Type} [LinearOrderedAddCommGroup G]
variable {X A B D T : Finset G} {F : Finset (Term G)} {H K : Finset (G × G)}

private def termsOn (X : Finset G) : Finset (Term G) :=
  (X.powerset ×ˢ X.powerset).image fun t => ⟨t.1, t.2⟩

/-- Distinct shortest DNFs as unordered sets of unordered literal sets. -/
noncomputable def shortestDNFs (X A B T : Finset G) : Finset (Finset (Term G)) := by
  classical
  exact (termsOn X).powerset.filter fun F => F.card = T.card ∧ Represents X A B T F id

theorem mem_shortestDNFs :
    F ∈ shortestDNFs X A B T ↔ F.card = T.card ∧ Represents X A B T F id := by
  classical
  constructor
  · exact fun hz => (mem_filter.mp hz).2
  · rintro ⟨hc, hr⟩
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, hc, hr⟩
    intro t ht
    have hu := hr.onScreen t ht
    exact mem_image.mpr ⟨(t.pos, t.neg),
      mem_product.mpr ⟨mem_powerset.mpr ((subset_union_left ..).trans hu),
        mem_powerset.mpr ((subset_union_right ..).trans hu)⟩, by cases t; rfl⟩

def formulaWidth (F : Finset (Term G)) : ℕ := ∑ t ∈ F, t.width

noncomputable def shortestDNFsAt (X A B T : Finset G) (k : ℕ) : Finset (Finset (Term G)) :=
  (shortestDNFs X A B T).filter fun F => formulaWidth F = k

theorem mem_shortestDNFsAt {k : ℕ} :
    F ∈ shortestDNFsAt X A B T k ↔ F ∈ shortestDNFs X A B T ∧ formulaWidth F = k :=
  mem_filter

theorem represents_image {ι : Type} [DecidableEq ι] {I : Finset ι} {R : ι → Term G}
    (h : Represents X A B T I R) : Represents X A B T (I.image R) id := by
  constructor
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    exact h.onScreen i hi
  · intro E hE
    rw [h.eval E hE]
    constructor
    · rintro ⟨i, hi, hhold⟩
      exact ⟨R i, mem_image_of_mem _ hi, hhold⟩
    · rintro ⟨t, ht, hhold⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
      exact ⟨i, hi, hhold⟩

private theorem placed_injective (ha : A.Nonempty) : Function.Injective (placed A B) :=
  fun u v he => shiftUnique ha (by
    have e : shift A u = shift A v := congrArg Term.pos he
    rw [e])

theorem theorem18_both_colours (h : Valid X A B T) (ha : A.Nonempty) (hb : B.Nonempty) :
    shortestDNFs X A B T = {T.image (placed A B)} := by
  ext F
  rw [mem_shortestDNFs, mem_singleton]
  constructor
  · rintro ⟨hc, hr⟩
    obtain ⟨j, _, hj, he⟩ := both_colours h ha hb (Term G) F id hr hc
    exact hj.symm.trans (image_congr (fun u hu => he u hu))
  · rintro rfl
    exact ⟨card_image_of_injective _ (placed_injective ha), represents_image (placementDNF h)⟩

def arcFormula (D T : Finset G) (H : Finset (G × G)) : Finset (Term G) :=
  T.image (arcTerms D H)

theorem arcTerm_injective (hD : D.Nonempty) : Function.Injective (arcTerms D H) :=
  fun u v he => shiftUnique hD (by
    have e : shift D u = shift D v := congrArg Term.pos he
    rw [e])

theorem arcFormula_shortest (h : Valid X D ∅ T)
    (hH : H ⊆ allowedArcs D T) (hs : HasSinks T H) :
    arcFormula D T H ∈ shortestDNFs X D ∅ T := by
  have hd : D.Nonempty := by simpa using h.mask
  exact mem_shortestDNFs.mpr
    ⟨card_image_of_injective _ (arcTerm_injective hd), represents_image (arc_represents h hH hs)⟩

theorem arcFormula_injective (h : Valid X D ∅ T)
    (hH : H ⊆ allowedArcs D T) (hK : K ⊆ allowedArcs D T)
    (he : arcFormula D T H = arcFormula D T K) : H = K := by
  have hd : D.Nonempty := by simpa using h.mask
  have same (u : G) (hu : u ∈ T) : arcTerms D H u = arcTerms D K u := by
    have hh : arcTerms D H u ∈ arcFormula D T H := mem_image_of_mem _ hu
    obtain ⟨v, _, hV⟩ := mem_image.mp (he ▸ hh)
    have e : v = u := shiftUnique hd (by
      have e : shift D v = shift D u := congrArg Term.pos hV
      rw [e])
    exact e ▸ hV.symm
  rw [← arcs_recovered h hH, ← arcs_recovered h hK]
  ext p
  obtain ⟨u, v⟩ := p
  simp only [mem_termArcs]
  apply and_congr_right
  intro hp
  rw [same u (mem_allowedArcs.mp hp).1]

private theorem index_black_terms (h : Valid X D ∅ T)
    (hF : F ∈ shortestDNFs X D ∅ T) :
    ∃ R : G → Term G, T.image R = F ∧ Represents X D ∅ T T R ∧
      ∀ u ∈ T, (R u).pos = shift D u := by
  obtain ⟨hc, hr⟩ := mem_shortestDNFs.mp hF
  obtain ⟨R, a⟩ := assignment h hr
  have onto := a.onto hc
  have hD : D.Nonempty := by simpa using h.mask
  refine ⟨R, onto, ?_, fun u hu => (a.black_exact h hr hc hD hu).1⟩
  constructor
  · exact fun u hu => hr.onScreen (R u) (a.toIndex u hu)
  · intro E hE
    rw [hr.eval E hE, ← onto]
    constructor
    · rintro ⟨t, ht, hholds⟩
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
      exact ⟨u, hu, hholds⟩
    · rintro ⟨u, hu, he⟩
      exact ⟨R u, mem_image_of_mem _ hu, he⟩

theorem representation_by_arcs (h : Valid X D ∅ T)
    (hF : F ∈ shortestDNFs X D ∅ T) :
    ∃ H ⊆ allowedArcs D T, HasSinks T H ∧ arcFormula D T H = F := by
  obtain ⟨R, hR, rep, pos⟩ := index_black_terms h hF
  let H := termArcs D T R
  have hH : H ⊆ allowedArcs D T := termArcs_allowed
  have hD : D.Nonempty := by simpa using h.mask
  have sinks : HasSinks T H := by
    by_cases hc : D.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.mp hc
      exact termArcs_singleton_sinks h rep pos
    · have hpos := card_pos.mpr hD
      exact path_sinks (by omega) hH (termArcs_no_opposites h rep pos)
  exact ⟨H, hH, sinks, (image_congr (fun u hu => terms_recovered h rep pos hu)).trans hR⟩

theorem arc_bijection (h : Valid X D ∅ T) :
    ∀ F ∈ shortestDNFs X D ∅ T,
      ∃! H, H ⊆ allowedArcs D T ∧ HasSinks T H ∧ arcFormula D T H = F := by
  intro F hF
  obtain ⟨H, hH, hs, he⟩ := representation_by_arcs h hF
  exact ⟨H, ⟨hH, hs, he⟩, fun K hK => arcFormula_injective h hK.1 hH (hK.2.2.trans he.symm)⟩

end Grid.Isolation.Shortest
