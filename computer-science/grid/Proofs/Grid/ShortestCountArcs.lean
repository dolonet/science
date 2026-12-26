import Grid.ShortestCountCore

namespace Grid.Isolation.Shortest
open Finset
variable {G : Type} [LinearOrderedAddCommGroup G]
variable {X D T : Finset G} {R : G → Term G} {H : Finset (G × G)} {u v x : G}

def termArcs (D T : Finset G) (R : G → Term G) : Finset (G × G) :=
  (allowedArcs D T).filter fun uv => shift D uv.2 \ shift D uv.1 ⊆ (R uv.1).neg

def NoOpposites (H : Finset (G × G)) : Prop :=
  ∀ u v, (u, v) ∈ H → (v, u) ∉ H

theorem mem_termArcs :
    (u, v) ∈ termArcs D T R ↔
      (u, v) ∈ allowedArcs D T ∧ shift D v \ shift D u ⊆ (R u).neg :=
  mem_filter

theorem termArcs_allowed : termArcs D T R ⊆ allowedArcs D T := filter_subset _ _

private theorem to_insertion (e : shift D v \ shift D u = {x}) :
    shift D v ⊆ insert x (shift D u) := by
  intro y hy
  by_cases hu : y ∈ shift D u
  · exact mem_insert_of_mem hu
  · exact mem_insert.mpr (Or.inl (mem_singleton.mp (e ▸ mem_sdiff.mpr ⟨hy, hu⟩)))

theorem terms_recovered (h : Valid X D ∅ T) (r : Represents X D ∅ T T R)
    (pos : ∀ u ∈ T, (R u).pos = shift D u) (hu : u ∈ T) :
    arcTerms D (termArcs D T R) u = R u := by
  refine Term.ext (pos u hu).symm ?_
  ext x
  rw [show (arcTerms D (termArcs D T R) u).neg = extraLiterals D (termArcs D T R) u from rfl,
    mem_extraLiterals]
  constructor
  · rintro ⟨v, hv, hx⟩
    exact (mem_termArcs.mp hv).2 hx
  · intro hx
    obtain ⟨v, hv, _, hV⟩ := literal_has_arc h r pos hu hx
    refine ⟨v, mem_termArcs.mpr ⟨mem_allowedArcs.mpr ⟨hu, hv, ?_⟩, ?_⟩, ?_⟩
    · simp [hV]
    · rw [hV]
      exact singleton_subset_iff.mpr hx
    · simp [hV]

theorem arcs_recovered (h : Valid X D ∅ T) (hH : H ⊆ allowedArcs D T) :
    termArcs D T (arcTerms D H) = H := by
  ext uv
  obtain ⟨u, v⟩ := uv
  rw [mem_termArcs]
  constructor
  · rintro ⟨hallowed, hsub⟩
    obtain ⟨hu, hv, hc⟩ := mem_allowedArcs.mp hallowed
    obtain ⟨x, hx⟩ := card_eq_one.mp hc
    have hex : x ∈ shift D v \ shift D u := hx.symm ▸ mem_singleton_self x
    obtain ⟨w, hw, hdiff⟩ := mem_extraLiterals.mp (hsub hex)
    obtain ⟨_, hwT, hwc⟩ := mem_allowedArcs.mp (hH hw)
    have hwu : w ≠ u := fun e => no_allowed_loop (e ▸ hH hw)
    have hvu : v ≠ u := fun e => no_allowed_loop (e ▸ hallowed)
    have hwe : shift D w \ shift D u = {x} := by
      obtain ⟨y, hy⟩ := card_eq_one.mp hwc
      have ex : x = y := mem_singleton.mp (hy ▸ hdiff)
      rw [hy, ex]
    have eq := other_placement_unique h hu hv hwT hvu hwu (to_insertion hx) (to_insertion hwe)
    exact eq.symm ▸ hw
  · intro hm
    exact ⟨hH hm, fun x hx => mem_extraLiterals.mpr ⟨v, hm, hx⟩⟩

/-- Opposite arcs leave the union of their two placements uncovered. -/
theorem termArcs_no_opposites (h : Valid X D ∅ T) (r : Represents X D ∅ T T R)
    (pos : ∀ u ∈ T, (R u).pos = shift D u) : NoOpposites (termArcs D T R) := by
  intro u v huv hvu
  obtain ⟨hallowed, hxneg⟩ := mem_termArcs.mp huv
  obtain ⟨hback, hyneg⟩ := mem_termArcs.mp hvu
  obtain ⟨hu, hv, hcx⟩ := mem_allowedArcs.mp hallowed
  obtain ⟨_, _, hcy⟩ := mem_allowedArcs.mp hback
  obtain ⟨x, hx⟩ := card_eq_one.mp hcx
  obtain ⟨y, hy⟩ := card_eq_one.mp hcy
  have hxD : x ∈ shift D v \ shift D u := hx.symm ▸ mem_singleton_self x
  have hyD : y ∈ shift D u \ shift D v := hy.symm ▸ mem_singleton_self y
  let E := insert x (shift D u)
  have heX : E ⊆ X := insert_subset (h.black hv (mem_sdiff.mp hxD).1) (h.black hu)
  obtain ⟨w, hw, hwm⟩ := (r.eval E heX).mp ⟨u, hu, subset_insert _ _, by simp⟩
  by_cases hwu : w = u
  · subst w
    exact disjoint_left.mp hwm.2 (hxneg hxD) (mem_insert_self _ _)
  · have hvs : v ≠ u := fun e => no_allowed_loop (e ▸ hallowed)
    have hpos : shift D w ⊆ E := by simpa only [← pos w hw] using hwm.1
    have eq := other_placement_unique h hu hv hw hvs hwu (to_insertion hx) hpos
    subst w
    exact disjoint_left.mp hwm.2 (hyneg hyD) (mem_insert_of_mem (mem_sdiff.mp hyD).1)

/-- For singleton masks, every set of candidate matches is realized by an image. -/
theorem termArcs_singleton_sinks (h : Valid X ({x} : Finset G) ∅ T)
    (r : Represents X {x} ∅ T T R) (pos : ∀ u ∈ T, (R u).pos = shift {x} u) :
    HasSinks T (termArcs {x} T R) := by
  intro S hS hs
  let E := S.image (x + ·)
  have match_iff (u : G) : shift ({x} : Finset G) u ⊆ E ↔ u ∈ S := by
    change ({x} : Finset G).image (· + u) ⊆ S.image (x + ·) ↔ u ∈ S
    constructor
    · intro hu
      obtain ⟨v, hv, e⟩ := mem_image.mp (hu (memShift x u (mem_singleton_self x)))
      exact add_left_cancel e ▸ hv
    · intro hu
      simp only [image_singleton, singleton_subset_iff]
      exact mem_image_of_mem _ hu
  have hE : E ⊆ X := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
    exact h.black (hS hu) (memShift x u (mem_singleton_self x))
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv, hm⟩ := (r.eval E hE).mp ⟨u, hS hu, (match_iff u).mpr hu, by simp⟩
  have hvS := (match_iff v).mp (by simpa only [← pos v hv] using hm.1)
  refine ⟨v, hvS, fun w hwS arc => ?_⟩
  obtain ⟨hallowed, hsub⟩ := mem_termArcs.mp arc
  obtain ⟨y, hy⟩ := card_eq_one.mp (mem_allowedArcs.mp hallowed).2.2
  have hyD : y ∈ shift {x} w \ shift {x} v := hy.symm ▸ mem_singleton_self y
  exact disjoint_left.mp hm.2 (hsub hyD) ((match_iff w).mpr hwS (mem_sdiff.mp hyD).1)

end Grid.Isolation.Shortest
