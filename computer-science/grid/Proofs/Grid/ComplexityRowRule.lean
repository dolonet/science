import Grid.ComplexityRelation

/-! # Section 7. Row rules and normalized one-dimensional grids -/
namespace Grid.Complexity.Row
open Finset
variable {n : ℕ} {u : Point} {A B T : Finset Point}
variable {mode : Mode} {r : Rule n mode}

theorem require_iff (n : ℕ) (mode : Mode) (A B T : Finset Point) :
    Recognition.require (length n) mode A B T ↔
      (mode ≠ .R → T = fits (cells n) (A ∪ B)) ∧
      (mode = .I → A ∪ B = box (sides (A ∪ B))) := by
  cases mode <;> simp [Recognition.require,cells]

theorem Related.require (h : Related r A B T) :
    Recognition.require (length n) mode A B T := by
  have hn := h.colours.origin r.first
  have hv := h.valid
  rw [require_iff]
  constructor
  · intro hm
    refine Subset.antisymm hv.allowed ?_
    intro u hu
    have hu' := (fits_iff hv.mask).mp hu
    have hz : off 0 ∈ A ∪ B := (h.colours.mask_off _).mpr r.first
    have hc : u ∈ cells n := by simpa using hu' (shifted hz u)
    obtain ⟨i,rfl⟩ := cell_index hc
    exact (h.active _).mpr (r.complete hm _ ((h.colours.inside _ _).mpr hu'))
  · intro hm
    exact (colours_box hv.mask hn).mp (h.colours.dense.mpr (r.dense hm))

def coloured (r : Rule n mode) (c : Bool) :=
  ((range n).filter (fun j => r.pattern j = some c)).image off

theorem to_colours (r : Rule n mode) :
    Colours r.pattern (coloured r true) (coloured r false) := by
  have h (c : Bool) (u : Point) :
      u ∈ coloured r c ↔ ∃ j, r.pattern j = some c ∧ off j = u := by
    constructor
    · intro hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      exact ⟨_,(mem_filter.mp hj).2,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      have hh : j < n := lt_of_not_ge (fun h => by rw [r.outside h] at hj; contradiction)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hh,hj⟩)
  exact ⟨h true,h false⟩

theorem to_rule (r : Rule n mode) :
    ∃ A B T, Related r A B T := by
  classical
  refine ⟨_,_,((range n).filter r.starts).image idx,to_colours r,?_⟩
  intro u
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact ⟨_,(mem_filter.mp hs).2,rfl⟩
  · rintro ⟨s,hs,rfl⟩
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (r.start_bound hs),hs⟩)

def pattern (A B : Finset Point) (j : ℕ) : Option Bool :=
  if off j ∈ A then some true else if off j ∈ B then some false else none

theorem read_colours (hv : Valid (cells n) A B T) (hn : (axes Unit).loc (A ∪ B) = 0) :
    Colours (pattern A B) A B := by
  have rep (u : Point) (h : u ∈ A ∪ B) : ∃ j, off j = u := by
    have he := (low_spec hv.mask ()).2 _ h
    change low (A ∪ B) = 0 at hn
    rw [hn] at he
    exact ⟨_,off_exists he⟩
  constructor
  · intro u
    constructor
    · intro hu
      obtain ⟨j,rfl⟩ := rep _ (mem_union.mpr (Or.inl hu))
      exact ⟨j,by simp [pattern,hu],rfl⟩
    · rintro ⟨j,h,rfl⟩
      by_contra hn
      simp only [pattern,if_neg hn] at h
      split at h <;> contradiction
  · intro u
    constructor
    · intro hu
      obtain ⟨j,rfl⟩ := rep _ (mem_union.mpr (Or.inr hu))
      have ha := disjoint_left.mp hv.sep.symm hu
      exact ⟨j,by simp [pattern,hu,ha],rfl⟩
    · rintro ⟨j,h,rfl⟩
      by_contra hn
      simp only [pattern,if_neg hn] at h
      split at h <;> contradiction

theorem of_rule (hv : Valid (cells n) A B T) (hn : (axes Unit).loc (A ∪ B) = 0)
    (hr : Recognition.require (length n) mode A B T) :
    ∃ r : Rule n mode, Related r A B T := by
  have hc := read_colours hv hn
  obtain ⟨hf,hd⟩ := (require_iff ..).mp hr
  have hs : ∀ u, u ∈ T ↔ ∃ s, idx s ∈ T ∧ idx s = u := by
    intro u
    refine ⟨fun h => ?_,fun ⟨_,hi,he⟩ => he ▸ hi⟩
    obtain ⟨i,rfl⟩ := cell_index ((Recognition.addresses hv hn).1 h)
    exact ⟨_,h,rfl⟩
  obtain ⟨v,hv'⟩ := hv.active
  obtain ⟨s,hs',_⟩ := (hs _).mp hv'
  have hz : off 0 ∈ A ∪ B := by
    obtain ⟨⟨u,hu,he⟩,_⟩ := low_spec hv.mask ()
    change low (A ∪ B) = 0 at hn
    rw [hn] at he
    exact (show u = off 0 from point_eq he) ▸ hu
  let r : Rule n mode := {
    pattern := pattern A B
    first := (hc.mask_off _).mp hz
    starts := fun s => idx s ∈ T
    hasStart := ⟨_,hs'⟩
    valid := fun s h => (hc.inside s _).mpr (hv.fits _ h)
    complete := fun h s hfit => (hf h).symm ▸
      (fits_iff hv.mask).mpr ((hc.inside _ _).mp hfit)
    dense := fun h => hc.dense.mp ((colours_box hv.mask hn).mpr (hd h))
  }
  exact ⟨r,hc,hs⟩

theorem rule_family (r : Rule n mode) :
    rowTable r.accepts ∈ Recognition.family (length n) mode := by
  obtain ⟨A,B,T,h⟩ := to_rule r
  apply (Recognition.normalized_family _).mp
  refine ⟨A,B,T,h.valid,h.colours.origin r.first,h.require,?_⟩
  exact (rowTable_ext (fun _ he => mem_powerset.mpr (mem_table.mp he).1)).mpr h.accepts

theorem family_rule {g : Finset (Finset Point)}
    (hg : g ∈ Recognition.family (length n) mode) :
    ∃ r : Rule n mode, rowTable r.accepts = g := by
  obtain ⟨A,B,T,hv,hn,hr,rfl⟩ := (Recognition.normalized_family _).mpr hg
  obtain ⟨r,h⟩ := of_rule hv hn hr
  exact ⟨r,(rowTable_ext (fun _ he => mem_powerset.mpr (mem_table.mp he).1)).mpr h.accepts⟩

theorem search_equiv (f : FunctionOn n) (mode : Mode) :
    Search mode f ↔ rowTable f ∈ Recognition.family (length n) mode := by
  constructor
  · rintro ⟨r,h⟩
    rw [show f = r.accepts from funext (fun x => propext (h x))]
    exact rule_family _
  · intro h
    obtain ⟨r,e⟩ := family_rule h
    refine ⟨r,fun x => ?_⟩
    rw [← table_support f,← e,table_support]

end Grid.Complexity.Row

