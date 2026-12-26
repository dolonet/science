import Grid.UniformTransportGeometry

/-! The search classes relevant to Corollary 14 are unchanged by this
window recoding. For the reverse transport rebase at one actual placement. -/
namespace Grid.UniformTransport.Embedding
open Finset Estimates
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
variable (e : Embedding G H)

theorem descend (b : H) {X : Finset G} {P Q S : Finset H}
    (h : Valid (e.push b X) P Q S) :
    ∃ (A B T : Finset G) (z : H), Valid X A B T ∧
      shift P z = e.push 0 A ∧ shift Q z = e.push 0 B ∧ shift S (-z) = e.push b T := by
  obtain ⟨v,hv⟩ := h.active
  let z := v-b
  have hh := h.rebase z
  have hb : b ∈ shift S (-z) := by
    have hs := shifted hv (-z)
    change v + -(v-b) ∈ shift S (-z) at hs
    convert hs using 1; abel
  have hp := hh.fits b hb
  have reduce {U : Finset H} (hu : U ⊆ shift P z ∪ shift Q z) : U ⊆ e.push 0 X := by
    intro x hx
    obtain ⟨y,hy,he⟩ := e.mem_push.mp (hp (shifted (hu hx) b))
    exact e.mem_push.mpr ⟨y,hy,by rw [add_zero]; exact add_right_cancel he⟩
  obtain ⟨A,_,ha⟩ := e.of_subset (reduce (subset_union_left ..))
  obtain ⟨B,_,hq⟩ := e.of_subset (reduce (subset_union_right ..))
  rw [← ha,← hq] at hh
  have hn := hh.mask
  rw [← e.push_union,e.push_nonempty] at hn
  have hs := hh.allowed
  rw [← e.push_union,e.fits_push 0 b X _ hn,sub_zero] at hs
  obtain ⟨T,_,ht⟩ := e.of_subset hs
  have hv : Valid (e.push b X) (e.push 0 A) (e.push 0 B) (e.push (b-0) T) := by
    simpa only [sub_zero,ht] using hh
  exact ⟨A,B,T,z,e.valid_push.mp hv,ha.symm,hq.symm,ht.symm⟩

theorem descended_table (b : H) {X : Finset G} {P Q S : Finset H}
    (h : Valid (e.push b X) P Q S) :
    ∃ (A B T : Finset G), Valid X A B T ∧ S.card = T.card ∧
      table (e.push b X) P Q S = e.tables b (table X A B T) := by
  obtain ⟨A,B,T,z,hV,hA,hB,hT⟩ := e.descend b h
  have hcard := congrArg Finset.card hT
  rw [shift_card,e.push_card] at hcard
  refine ⟨A,B,T,hV,hcard,?_⟩
  rw [← rebase_table _ P Q S z,hA,hB,hT]
  simpa only [sub_zero] using e.table_push 0 b X A B T

theorem search_image (b : H) (X : Finset G) :
    e.families b (searches X) = searches (e.push b X) := by
  ext f
  rw [families,Finset.mem_map]
  change (∃ g ∈ searches X, e.tables b g = f) ↔ _
  rw [mem_searches]
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨A,B,T,h,rfl⟩ := mem_searches.mp hg
    refine ⟨e.push 0 A,e.push 0 B,e.push (b-0) T,e.valid_push.mpr h,?_⟩
    exact (e.table_push ..).symm
  · rintro ⟨A,B,T,h,rfl⟩
    obtain ⟨P,Q,S,hV,_,he⟩ := e.descended_table b h
    exact ⟨table X P Q S,mem_searches.mpr ⟨P,Q,S,hV,rfl⟩,he.symm⟩

theorem push_search (b : H) (X : Finset G) (f : Finset (Finset G)) :
    IsSearch (e.push b X) (e.tables b f) ↔ IsSearch X f := by
  rw [← mem_searches,← e.search_image,← mem_searches]
  exact Finset.mem_map' _

theorem push_closed (b : H) (X : Finset G) (f : Finset (Finset G)) :
    White.Closed (e.push b X) (e.tables b f) ↔ White.Closed X f := by
  constructor
  · intro h U hU z hz
    have hs : shift (e.push b U) (e.hom z+b-b) ⊆ e.push b X := by
      rwa [e.shift_push,e.push_subset]
    have hm := h _ (e.push_mem_tables.mpr hU) _ hs
    rwa [e.shift_push,e.push_mem_tables] at hm
  · intro h V hV z hz
    obtain ⟨U,hU,rfl⟩ := e.mem_tables.mp hV
    rcases U.eq_empty_or_nonempty with hE|hE
    · subst U
      simpa only [e.push_empty,empty_shift] using e.push_mem_tables.mpr hU
    · obtain ⟨s,rfl⟩ := e.fit_range hE hz
      rw [← add_sub_assoc,e.shift_push,e.push_subset] at hz
      rw [← add_sub_assoc,e.shift_push,e.push_mem_tables]
      exact h _ hU _ hz

theorem push_dictionary (b : H) {X : Finset G} {f : Finset (Finset G)}
    (hs : IsSearch X f) :
    Dictionary (e.push b X) (e.tables b f) ↔ Dictionary X f := by
  have hf : ∀ U ∈ f, U ⊆ X := by
    obtain ⟨A,B,T,_,rfl⟩ := hs
    exact fun _ hU => (mem_table.mp hU).1
  have hg (U) (hU : U ∈ e.tables b f) : U ⊆ e.push b X := by
    obtain ⟨V,hV,rfl⟩ := e.mem_tables.mp hU
    exact e.push_subset.mpr (hf V hV)
  rw [dictionary_invariant hg,dictionary_invariant hf]
  change ((∅ ∉ e.tables b f) ∧ White.Closed (e.push b X) (e.tables b f)) ↔
    ((∅ ∉ f) ∧ White.Closed X f)
  rw [e.push_closed,← e.push_empty b,e.push_mem_tables]

theorem push_movable (b : H) (X : Finset G) (f : Finset (Finset G)) :
    Movable (e.push b X) (e.tables b f) ↔ Movable X f := by
  simp only [Movable,e.mem_tables]
  constructor
  · rintro ⟨U,⟨V,hV,rfl⟩,hU,hm⟩
    have hn := e.push_nonempty.mp hU
    rw [e.fits_push b b X V hn,e.push_card] at hm
    exact ⟨V,hV,hn,hm⟩
  · rintro ⟨V,hV,hn,hm⟩
    exact ⟨e.push b V,⟨V,hV,rfl⟩,e.push_nonempty.mpr hn,by
      rwa [e.fits_push b b X V hn,e.push_card]⟩

theorem push_several (b : H) (X : Finset G) (f : Finset (Finset G)) :
    Several (e.push b X) (e.tables b f) ↔ Several X f := by
  constructor
  · rintro ⟨A,B,T,h,hf,hT⟩
    obtain ⟨P,Q,S,hV,he,hp⟩ := e.descended_table b h
    refine ⟨P,Q,S,hV,Finset.map_injective _ (hf.trans hp),by rwa [← he]⟩
  · rintro ⟨A,B,T,h,rfl,hT⟩
    exact ⟨e.push 0 A,e.push 0 B,e.push (b-0) T,e.valid_push.mpr h,
      (e.table_push ..).symm,by rwa [e.push_card]⟩

theorem family_card (b : H) (X : Finset G)
    {S : Finset (Finset (Finset G))} {T : Finset (Finset (Finset H))}
    (hT : T ⊆ searches (e.push b X))
    (h : ∀ f ∈ searches X, e.tables b f ∈ T ↔ f ∈ S)
    (hS : S ⊆ searches X) : T.card = S.card := by
  have he : T = e.families b S := by
    ext f
    rw [families,Finset.mem_map]
    change f ∈ T ↔ ∃ g ∈ S, e.tables b g = f
    constructor
    · intro hf
      have hh := hT hf
      rw [← e.search_image] at hh
      obtain ⟨g,hg,rfl⟩ := Finset.mem_map.mp hh
      exact ⟨g,(h g hg).mp hf,rfl⟩
    · rintro ⟨g,hg,rfl⟩
      exact (h g (hS hg)).mpr hg
  rw [he,families,card_map]

end Grid.UniformTransport.Embedding
