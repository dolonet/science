import Regions

namespace Andreev.Routing

open Andreev.Network

abbrev Node (V E : Type) := V ⊕ (E × Bool)
abbrev Port (E : Type) := (E × Bool) ⊕ E

variable {V E I : Type}

/-- An arm on the false side starts at the source, and one on the true
side starts at the destination. -/
def armVertex (H : Graph V E I) (k : E × Bool) : V :=
  if k.2 then H.dst k.1 else H.src k.1

def start (H : Graph V E I) : Port E → Node V E
  | .inl k => .inl (armVertex H k)
  | .inr e => .inr (e, false)

def finish (_H : Graph V E I) : Port E → Node V E
  | .inl k => .inr k
  | .inr e => .inr (e, true)

theorem start_ne_finish (H : Graph V E I) (i : Port E) :
    start H i ≠ finish H i := by
  cases i <;> simp [start, finish]

private theorem exists_arm (H : Graph V E I) (v : V) :
    ∃ k, armVertex H k = v := by
  cases H.connected v with
  | refl => exact ⟨(H.anchor, false), rfl⟩
  | tail _ adj =>
    rcases adj with ⟨e, ⟨_, hd⟩ | ⟨hs, _⟩⟩
    · exact ⟨(e, true), hd⟩
    · exact ⟨(e, false), hs⟩

/-- Unite the arms at each original vertex and keep the middles as links.
Separation of port routes with disjoint endpoints gives the incidences of
the original graph. -/
theorem explicit_arms {V E I A X : Type} [Fintype V] [Fintype E] [DecidableEq A]
    (H : Graph V E I) (s t : A → X) (F : Port E → Finset A) (g : Node V E → A)
    (h : ∀ i, g (start H i) ∈ F i ∧ g (finish H i) ∈ F i ∧ Linked s t (F i))
    (hsep : ∀ i j, Meets s t (F i) (F j) →
      start H i = start H j ∨ start H i = finish H j ∨
      finish H i = start H j ∨ finish H i = finish H j) :
    ∃ R M, Segments H s t R M ∧ (∀ v i, i ∈ R v → ∃ j, i ∈ F j) ∧
      (∀ e i, i ∈ M e → ∃ j, i ∈ F j) ∧
      (∀ v i, i ∈ R v ↔ ∃ k, armVertex H k = v ∧ i ∈ F (.inl k)) ∧
      (∀ e, M e = F (.inr e)) := by
  classical
  let R (v : V) : Finset A :=
    (Finset.univ.filter fun k : E × Bool => armVertex H k = v).biUnion
      fun k => F (.inl k)
  let M (e : E) : Finset A := F (.inr e)
  have region_mem {v : V} {i : A} :
      i ∈ R v ↔ ∃ k, armVertex H k = v ∧ i ∈ F (.inl k) := by
    simp [R]
  have at_region {v : V} {x : X} :
      AtVertex s t (R v) x ↔ ∃ k, armVertex H k = v ∧ AtVertex s t (F (.inl k)) x := by
    constructor
    · rintro ⟨i, hi, hx⟩
      obtain ⟨k, hk, hki⟩ := region_mem.mp hi
      exact ⟨k, hk, i, hki, hx⟩
    · rintro ⟨k, hk, i, hi, hx⟩
      exact ⟨i, region_mem.mpr ⟨k, hk, hi⟩, hx⟩
  have linked_region (v : V) : Linked s t (R v) := by
    intro P hP x y hx hy hp
    obtain ⟨k, hk, hxk⟩ := at_region.mp hx
    obtain ⟨l, hl, hyl⟩ := at_region.mp hy
    -- Every arm in this region contains the address of the original vertex.
    let a := g (.inl v)
    have at_center {u : E × Bool} (hu : armVertex H u = v) :
        AtVertex s t (F (.inl u)) (s a) := by
      have ha := (h (.inl u)).1
      change g (.inl (armVertex H u)) ∈ F (.inl u) at ha
      rw [hu] at ha
      exact ⟨a, ha, Or.inl rfl⟩
    have propagate {u : E × Bool} (hu : armVertex H u = v) :
        ∀ x y, AtVertex s t (F (.inl u)) x → AtVertex s t (F (.inl u)) y → P x → P y :=
      (h (.inl u)).2.2 P fun i hi => hP i (region_mem.mpr ⟨u, hu, hi⟩)
    exact propagate hl _ _ (at_center hl) hyl (propagate hk _ _ hxk (at_center hk) hp)
  have separate_regions (u v : V) (huv : Meets s t (R u) (R v)) : u = v := by
    obtain ⟨x, hx, hy⟩ := huv
    obtain ⟨k, hk, hxk⟩ := at_region.mp hx
    obtain ⟨l, hl, hyl⟩ := at_region.mp hy
    have contact := hsep (.inl k) (.inl l) ⟨x, hxk, hyl⟩
    simp [start, finish] at contact
    rcases contact with he | rfl
    · exact hk.symm.trans (he.trans hl)
    · exact hk.symm.trans hl
  have separate_middles (e f : E) (hef : Meets s t (M e) (M f)) : e = f := by
    simpa [start, finish] using hsep (.inr e) (.inr f) hef
  have at_private_end (e : E) (b : Bool) :
      Meets s t (M e) (R (armVertex H (e, b))) := by
    let a := g (.inr (e, b))
    refine ⟨s a, ?_, at_region.mpr ⟨(e, b), rfl, a, (h (.inl (e, b))).2.1, Or.inl rfl⟩⟩
    cases b
    · exact ⟨a, (h (.inr e)).1, Or.inl rfl⟩
    · exact ⟨a, (h (.inr e)).2.1, Or.inl rfl⟩
  have middle_incident (e : E) (v : V) (hev : Meets s t (M e) (R v)) :
      v = H.src e ∨ v = H.dst e := by
    obtain ⟨x, hx, hy⟩ := hev
    obtain ⟨⟨f, b⟩, hk, hyk⟩ := at_region.mp hy
    have contact := hsep (.inr e) (.inl (f, b)) ⟨x, hx, hyk⟩
    cases b
    · have he : e = f := by simpa [start, finish] using contact
      exact Or.inl (hk.symm.trans (congrArg H.src he.symm))
    · have he : e = f := by simpa [start, finish] using contact
      exact Or.inr (hk.symm.trans (congrArg H.dst he.symm))
  refine ⟨R, M, ?_, ?_, (fun e i hi => ⟨.inr e, hi⟩), (fun _ _ => region_mem),
    fun _ => rfl⟩
  · refine ⟨⟨?_, separate_regions⟩, (fun e => (h (.inr e)).2.2), separate_middles,
      (fun e => at_private_end e false), (fun e => at_private_end e true), middle_incident⟩
    intro v
    obtain ⟨k, hk⟩ := exists_arm H v
    exact ⟨⟨_, region_mem.mpr ⟨k, hk, (h (.inl k)).1⟩⟩, linked_region v⟩
  · intro v i hi
    obtain ⟨k, _, hki⟩ := region_mem.mp hi
    exact ⟨.inl k, hki⟩

/-- Extract the segments and route membership from the explicit construction. -/
theorem arms {V E I A X : Type} [Fintype V] [Fintype E] [DecidableEq A]
    (H : Graph V E I) (s t : A → X) (F : Port E → Finset A) (g : Node V E → A)
    (h : ∀ i, g (start H i) ∈ F i ∧ g (finish H i) ∈ F i ∧ Linked s t (F i))
    (hsep : ∀ i j, Meets s t (F i) (F j) →
      start H i = start H j ∨ start H i = finish H j ∨
      finish H i = start H j ∨ finish H i = finish H j) :
    ∃ R M, Segments H s t R M ∧ (∀ v i, i ∈ R v → ∃ j, i ∈ F j) ∧
      ∀ e i, i ∈ M e → ∃ j, i ∈ F j := by
  obtain ⟨R, M, hsegments, hR, hM, _, _⟩ := explicit_arms H s t F g h hsep
  exact ⟨R, M, hsegments, hR, hM⟩

#print axioms start_ne_finish
#print axioms explicit_arms
#print axioms arms

end Andreev.Routing
