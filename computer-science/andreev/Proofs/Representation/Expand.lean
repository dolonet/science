import GrowTest

namespace Andreev.Routing

open Andreev.Network

variable {V E D A X : Type}

private theorem atVertex_mono {s t : A → X} {F G : Finset A} {x : X}
    (hFG : F ⊆ G) (hx : AtVertex s t F x) : AtVertex s t G x := by
  obtain ⟨i, hi, hxi⟩ := hx
  exact ⟨i, hFG hi, hxi⟩

private theorem atVertex_insert [DecidableEq A] {s t : A → X} {F : Finset A}
    {i : A} {x : X} :
    AtVertex s t (insert i F) x ↔ AtVertex s t F x ∨ (s i = x ∨ t i = x) := by
  constructor
  · rintro ⟨j, hj, hjx⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Or.inr hjx
    · exact Or.inl ⟨j, hj, hjx⟩
  · rintro (hx | hxi)
    · exact atVertex_mono (Finset.subset_insert i F) hx
    · exact ⟨i, Finset.mem_insert_self i F, hxi⟩

private theorem linked_insert [DecidableEq A] {s t : A → X} {F : Finset A} {i : A}
    (hF : Linked s t F) (htouch : ∃ a, AtVertex s t F a ∧ (s i = a ∨ t i = a)) :
    Linked s t (insert i F) := by
  obtain ⟨a, ha, haEnd⟩ := htouch
  intro P hP x y hx hy hxP
  have hedge : P (s i) ↔ P (t i) := hP i (Finset.mem_insert_self i F)
  have hold : ∀ j ∈ F, P (s j) ↔ P (t j) :=
    fun j hj => hP j (Finset.mem_insert_of_mem hj)
  have anchor (z : X) (hz : AtVertex s t (insert i F) z) : P z ↔ P a := by
    rcases atVertex_insert.mp hz with hz | hz
    · exact ⟨hF P hold z a hz ha, hF P hold a z ha hz⟩
    · rcases haEnd with rfl | rfl <;> rcases hz with rfl | rfl
      · exact Iff.rfl
      · exact hedge.symm
      · exact hedge
      · exact Iff.rfl
  exact (anchor y hy).mpr ((anchor x hx).mp hxP)

private theorem linked_boundary {s t : A → X} {F : Finset A} {P : X → Prop}
    (hF : Linked s t F) {x y : X} (hx : AtVertex s t F x) (hy : AtVertex s t F y)
    (hxP : P x) (hyP : ¬ P y) :
    ∃ i ∈ F, (P (s i) ∧ ¬ P (t i)) ∨ (P (t i) ∧ ¬ P (s i)) := by
  classical
  by_contra hboundary
  apply hyP (hF P ?_ x y hx hy hxP)
  intro i hi
  constructor
  · intro hs
    by_contra ht
    exact hboundary ⟨i, hi, Or.inl ⟨hs, ht⟩⟩
  · intro ht
    by_contra hs
    exact hboundary ⟨i, hi, Or.inr ⟨ht, hs⟩⟩

/-- Adding an edge of a segment to its source region preserves the segment conditions
if the edge touches the source and neither endpoint meets any other region. -/
private theorem insert_segment_edge [DecidableEq V] [DecidableEq A] {H : Graph V E D} {s t : A → X}
    {U : V → Finset A} {M : E → Finset A} (h : Segments H s t U M) {e : E} {i : A}
    (hi : i ∈ M e) (htouch : ∃ x, AtVertex s t (U (H.src e)) x ∧ (s i = x ∨ t i = x))
    (hdisjoint : ∀ w, w ≠ H.src e → ∀ x, (s i = x ∨ t i = x) →
      ¬ AtVertex s t (U w) x) :
    Segments H s t (addEdge H U (e, i)) M := by
  let U' := addEdge H U (e, i)
  have hsource : U' (H.src e) = insert i (U (H.src e)) := by
    simp [U', addEdge]
  have hother (w : V) (hw : w ≠ H.src e) : U' w = U w := by
    simp [U', addEdge, hw]
  have hsub : U ≤ U' := by
    intro w
    by_cases hw : w = H.src e
    · subst w
      rw [hsource]
      exact Finset.subset_insert i _
    · rw [hother w hw]
  have hnew (w : V) (x : X) (hx : AtVertex s t (U' w) x) :
      AtVertex s t (U w) x ∨ (w = H.src e ∧ (s i = x ∨ t i = x)) := by
    by_cases hw : w = H.src e
    · subst w
      rw [hsource] at hx
      exact (atVertex_insert.mp hx).imp id (fun hxi => ⟨rfl, hxi⟩)
    · rw [hother w hw] at hx
      exact Or.inl hx
  have hregions : Regions s t U' := by
    constructor
    · intro w
      refine ⟨(h.regions.1 w).1.mono (hsub w), ?_⟩
      by_cases hw : w = H.src e
      · subst w
        rw [hsource]
        exact linked_insert (h.regions.1 _).2 htouch
      · rw [hother w hw]
        exact (h.regions.1 w).2
    · rintro u v ⟨x, hxu, hxv⟩
      rcases hnew u x hxu with hxu | ⟨hu, hxi⟩
      · rcases hnew v x hxv with hxv | ⟨hv, hxi⟩
        · exact h.regions.2 u v ⟨x, hxu, hxv⟩
        · by_contra huv
          exact hdisjoint u (fun hu => huv (hu.trans hv.symm)) x hxi hxu
      · rcases hnew v x hxv with hxv | ⟨hv, _⟩
        · by_contra huv
          exact hdisjoint v (fun hv => huv (hu.trans hv.symm)) x hxi hxv
        · exact hu.trans hv.symm
  have hmeets (f : E) (w : V) (hw : Meets s t (M f) (U w)) :
      Meets s t (M f) (U' w) := by
    obtain ⟨x, hxf, hxw⟩ := hw
    exact ⟨x, hxf, atVertex_mono (hsub w) hxw⟩
  refine ⟨hregions, h.links, h.separate, fun f => hmeets f _ (h.left f),
    fun f => hmeets f _ (h.right f), ?_⟩
  · rintro f w ⟨x, hxf, hxw⟩
    rcases hnew w x hxw with hxw | ⟨hw, hxi⟩
    · exact h.incident f w ⟨x, hxf, hxw⟩
    · have hfe : f = e := h.separate f e ⟨x, hxf, ⟨i, hi, hxi⟩⟩
      exact Or.inl (hw.trans (congrArg H.src hfe.symm))

/-- An eligible segment edge can be added to its source region. -/
theorem Segments.grow [DecidableEq V] [DecidableEq A] {H : Graph V E D}
    {s t : A → X} {U : V → Finset A} {M : E → Finset A}
    (h : Segments H s t U M) {p : E × A} (ok : CanGrow H s t U M p) :
    Segments H s t (addEdge H U p) M := by
  obtain ⟨e, i⟩ := p
  obtain ⟨hi, _, htouch, hsd, htd⟩ := ok
  apply insert_segment_edge h hi
  · rcases htouch with hs | ht
    · exact ⟨s i, hs, Or.inl rfl⟩
    · exact ⟨t i, ht, Or.inr rfl⟩
  · intro w hw x hxi hx
    have hwd : w = H.dst e :=
      (h.incident e w ⟨x, ⟨i, hi, hxi⟩, hx⟩).resolve_left hw
    subst w
    rcases hxi with rfl | rfl
    · exact hsd hx
    · exact htd hx

/-- If no eligible edge can be added, every segment crosses its incident regions. -/
theorem Segments.cross_of_closed {H : Graph V E D}
    {s t : A → X} {U : V → Finset A} {M : E → Finset A}
    (h : Segments H s t U M) (closed : ¬∃ p, CanGrow H s t U M p) :
    ∀ e : E, ∃ i ∈ M e, Crosses H s t U e i := by
  classical
  intro e
  have hdisjoint (x : X) (hxs : AtVertex s t (U (H.src e)) x)
      (hxd : AtVertex s t (U (H.dst e)) x) : False :=
    H.loopless e (h.regions.2 _ _ ⟨x, hxs, hxd⟩)
  obtain ⟨x, hxe, hxs⟩ := h.left e
  obtain ⟨y, hye, hyd⟩ := h.right e
  obtain ⟨i, hi, hboundary⟩ := linked_boundary (h.links e) hxe hye hxs
    (fun hys => hdisjoint y hys hyd)
  by_contra hcross
  have hnotmem : i ∉ U (H.src e) := by
    intro himem
    rcases hboundary with ⟨_, ht⟩ | ⟨_, hs⟩
    · exact ht ⟨i, himem, Or.inr rfl⟩
    · exact hs ⟨i, himem, Or.inl rfl⟩
  apply closed
  refine ⟨(e, i), hi, hnotmem, ?_⟩
  rcases hboundary with ⟨hs, _⟩ | ⟨ht, _⟩
  · exact ⟨Or.inl hs, fun hsd => hdisjoint _ hs hsd,
      fun htd => hcross ⟨i, hi, Or.inl ⟨hs, htd⟩⟩⟩
  · exact ⟨Or.inr ht, fun hsd => hcross ⟨i, hi, Or.inr ⟨hsd, ht⟩⟩,
      fun htd => hdisjoint _ ht htd⟩

/-- The regions can be enlarged within the available segments so that every segment
contains an edge between its two incident regions. -/
theorem expand {V E I A X : Type} [Fintype V] [Fintype E] [Fintype A]
    {H : Graph V E I} {s t : A → X} {R : V → Finset A} {M : E → Finset A}
    (h : Segments H s t R M) :
    ∃ U : V → Finset A, Regions s t U ∧
      (∀ v i, i ∈ U v → i ∈ R v ∨ ∃ e, i ∈ M e) ∧
      ∀ e, ∃ i ∈ M e, Crosses H s t U e i := by
  classical
  let eligible : Set (V → Finset A) :=
    {U | R ≤ U ∧ Segments H s t U M ∧ ∀ v i, i ∈ U v → i ∈ R v ∨ ∃ e, i ∈ M e}
  have hR : R ∈ eligible := ⟨le_rfl, h, fun _ _ hi => Or.inl hi⟩
  obtain ⟨U, hUeligible, hmax⟩ :=
    (Set.toFinite eligible).exists_maximal_wrt id eligible ⟨R, hR⟩
  have ⟨hRU, hU, hallowed⟩ :
      R ≤ U ∧ Segments H s t U M ∧ ∀ v i, i ∈ U v → i ∈ R v ∨ ∃ e, i ∈ M e :=
    hUeligible
  refine ⟨U, hU.regions, hallowed, ?_⟩
  apply hU.cross_of_closed
  rintro ⟨⟨e, i⟩, ok⟩
  let U' := addEdge H U (e, i)
  have hsub : U ≤ U' := by
    intro w
    by_cases hw : w = H.src e <;> simp [U', addEdge, hw]
  have hU'eligible : U' ∈ eligible := by
    refine ⟨le_trans hRU hsub, hU.grow ok, ?_⟩
    intro w j hj
    by_cases hw : w = H.src e
    · subst w
      simp [U', addEdge, Finset.mem_insert] at hj
      rcases hj with rfl | hj
      · exact Or.inr ⟨e, ok.1⟩
      · exact hallowed (H.src e) j hj
    · exact hallowed w j (by simpa [U', addEdge, hw] using hj)
  have heq : U = U' := hmax U' hU'eligible hsub
  have himem : i ∈ U' (H.src e) := by simp [U', addEdge]
  exact ok.2.1 (heq.symm ▸ himem)

end Andreev.Routing

#print axioms Andreev.Routing.Segments.grow
#print axioms Andreev.Routing.Segments.cross_of_closed
#print axioms Andreev.Routing.expand
