import Grid.Recovery

/-! Whole-figure dictionaries on arbitrary finite windows. -/
namespace Grid
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A B T E U V S P Q : Finset G} {v w : G} {f : Finset (Finset G)}

def fits (X U : Finset G) : Finset G :=
  (U.biUnion fun a => X.image (fun b => b - a)).filter (fun v => shift U v ⊆ X)

theorem fits_iff (hu : U.Nonempty) : v ∈ fits X U ↔ shift U v ⊆ X := by
  refine ⟨fun h => (mem_filter.mp h).2,fun hv => mem_filter.mpr ⟨?_,hv⟩⟩
  obtain ⟨a,ha⟩ := hu
  exact mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨a+v,hv (shifted ha v),by simp [add_comm]⟩⟩

theorem Valid.allowed (h : Valid X A B T) : T ⊆ Grid.fits X (A ∪ B) :=
  fun _ hv => (fits_iff h.mask).mpr (h.fits _ hv)

theorem Valid.fitsBlack (h : Valid X A B T) (ha : A.Nonempty) :
    Grid.fits X (A ∪ B) ⊆ Grid.fits X A := fun _ hv =>
  (fits_iff ha).mpr ((shift_subset (subset_union_left A B) _).trans ((fits_iff h.mask).mp hv))

def figure (X U : Finset G) := (fits X U).image (shift U)

theorem mem_figure (hu : U.Nonempty) :
    E ∈ figure X U ↔ E ⊆ X ∧ ∃ v, shift U v = E := by
  simp only [figure,mem_image,fits_iff hu]
  constructor
  · rintro ⟨v,h,rfl⟩
    exact ⟨h,v,rfl⟩
  · rintro ⟨h,v,rfl⟩
    exact ⟨v,h,rfl⟩

def Dictionary (X : Finset G) (f : Finset (Finset G)) : Prop :=
  ∃ D : Finset (Finset G), (∀ U ∈ D, U.Nonempty ∧ U ⊆ X) ∧ f = D.biUnion (figure X)

def Invariant (X : Finset G) (f : Finset (Finset G)) : Prop :=
  ∅ ∉ f ∧ ∀ E ∈ f, ∀ z, shift E z ⊆ X → shift E z ∈ f

theorem dictionary_invariant (hs : ∀ E ∈ f, E ⊆ X) :
    Dictionary X f ↔ Invariant X f := by
  constructor
  · rintro ⟨D,hd,rfl⟩
    constructor
    · intro he
      obtain ⟨U,hu,h⟩ := mem_biUnion.mp he
      obtain ⟨_,v,hv⟩ := (mem_figure (hd U hu).1).mp h
      have hh := (nonempty_shift (v := v)).mpr (hd U hu).1
      rw [hv] at hh
      exact not_nonempty_empty hh
    · intro E he z hz
      obtain ⟨U,hu,h⟩ := mem_biUnion.mp he
      obtain ⟨_,v,rfl⟩ := (mem_figure (hd U hu).1).mp h
      exact mem_biUnion.mpr ⟨U,hu,(mem_figure (hd U hu).1).mpr
        ⟨hz,v+z,(shift_shift _ _ _).symm⟩⟩
  · intro h
    have ne : ∀ U ∈ f, U.Nonempty :=
      fun U hu => nonempty_iff_ne_empty.mpr fun e => h.1 (e ▸ hu)
    refine ⟨f,fun U hu => ⟨ne U hu,hs U hu⟩,?_⟩
    ext E
    constructor
    · intro he
      exact mem_biUnion.mpr ⟨E,he,(mem_figure (ne E he)).mpr ⟨hs E he,0,shift_zero _⟩⟩
    · intro he
      obtain ⟨U,hu,he⟩ := mem_biUnion.mp he
      obtain ⟨hh,v,rfl⟩ := (mem_figure (ne U hu)).mp he
      exact h.2 U hu v hh

theorem dictionary_table : Dictionary X (table X A B T) ↔ Invariant X (table X A B T) :=
  dictionary_invariant fun _ he => (mem_table.mp he).1

theorem theorem4 (o : Anchor G) (h : Valid X A B T) :
    Dictionary X (table X A B T) ↔
      A.Nonempty ∧ T = fits X (A ∪ B) ∧ fits X (A ∪ B) = fits X A := by
  rw [dictionary_table]
  constructor
  · intro hi
    obtain ⟨v,hv⟩ := h.active
    have ha : A.Nonempty := by
      by_contra hn
      have hh := h.black_mem hv
      rw [show shift A v = ∅ by rw [not_nonempty_iff_eq_empty.mp hn,empty_shift]] at hh
      exact hi.1 hh
    have ht : fits X A ⊆ T := by
      intro u hu
      have sub := (fits_iff ha).mp hu
      have ee : shift (shift A v) (u-v) = shift A u := by simp [add_comm]
      have he := hi.2 _ (h.black_mem hv) (u-v) (by rwa [ee])
      rw [ee] at he
      obtain ⟨_,w,hw,hm,_⟩ := mem_table.mp he
      exact o.free ha (eq_of_subset_of_card_le hm (by simp)) ▸ hw
    exact ⟨ha,Subset.antisymm h.allowed ((h.fitsBlack ha).trans ht),
      Subset.antisymm (h.fitsBlack ha) (ht.trans h.allowed)⟩
  · rintro ⟨ha,et,eu⟩
    have e := et.trans eu
    constructor
    · intro hm
      obtain ⟨_,v,_,hh,_⟩ := mem_table.mp hm
      exact not_nonempty_empty ((nonempty_shift.mpr ha).mono hh)
    · intro E he z hz
      obtain ⟨_,v,_,hm,hb⟩ := mem_table.mp he
      have ma := shift_subset hm z
      have mb := shift_disjoint hb z
      rw [shift_shift] at ma mb
      exact mem_table.mpr ⟨hz,v+z,e.symm ▸ (fits_iff ha).mpr (ma.trans hz),ma,mb⟩

theorem theorem4_simple (o : Anchor G) (h : Valid X A B T) :
    Dictionary X (table X A B T) ↔ A.Nonempty ∧ T = fits X A := by
  rw [theorem4 o h]
  constructor
  · exact fun ⟨ha,t,u⟩ => ⟨ha,t.trans u⟩
  · rintro ⟨ha,et⟩
    have ee := Subset.antisymm (h.fitsBlack ha) (et ▸ h.allowed : fits X A ⊆ fits X (A ∪ B))
    exact ⟨ha,et.trans ee.symm,ee⟩

theorem theorem4_layer (o : Anchor G) (h : Valid X A B T) :
    Dictionary X (table X A B T) ↔
      ∃ U : Finset G, U.Nonempty ∧ T.image (shift A) = figure X U := by
  rw [theorem4_simple o h]
  constructor
  · rintro ⟨ha,rfl⟩
    exact ⟨A,ha,rfl⟩
  rintro ⟨U,hu,eq⟩
  obtain ⟨v,hv⟩ := h.active
  obtain ⟨_,w,hw⟩ := (mem_figure hu).mp (eq ▸ mem_image_of_mem _ hv)
  have ha := nonempty_shift.mp (hw ▸ (nonempty_shift.mpr hu : (shift U w).Nonempty) :
    (shift A v).Nonempty)
  refine ⟨ha,Subset.antisymm (h.allowed.trans (h.fitsBlack ha)) ?_⟩
  intro u hux
  have he : shift A u ∈ figure X U := (mem_figure hu).mpr ⟨(fits_iff ha).mp hux,
    w+(u-v),by rw [← shift_shift,hw,shift_shift]; simp [add_comm]⟩
  rw [← eq] at he
  obtain ⟨b,hb,eb⟩ := mem_image.mp he
  exact o.free ha eb ▸ hb

def IsSearch (X : Finset G) (f : Finset (Finset G)) : Prop :=
  ∃ A B T, Valid X A B T ∧ f = table X A B T

theorem singleton_search (hx : X.Nonempty) (he : E ⊆ X) :
    IsSearch X {E} := by
  have e : E ∪ (X \ E) = X := by
    ext x; simp only [mem_union,mem_sdiff]; exact ⟨fun h => h.elim (fun h => he h) And.left,
      fun h => or_iff_not_imp_left.mpr fun hn => ⟨h,hn⟩⟩
  have h : Valid X E (X \ E) {0} :=
    ⟨disjoint_sdiff,by rwa [e],singleton_nonempty _,by simp [e]⟩
  refine ⟨_,_,_,h,?_⟩
  ext D
  rw [mem_singleton,mem_table]
  constructor
  · rintro rfl
    exact mem_table.mp (by simpa using h.black_mem (mem_singleton_self 0))
  · rintro ⟨hs,v,hv,ma,hb⟩
    rw [mem_singleton] at hv
    subst v
    rw [shift_zero] at ma hb
    exact Subset.antisymm (fun x hd => by
      by_contra he'
      exact disjoint_left.mp hb (mem_sdiff.mpr ⟨hs hd,he'⟩) hd) ma

theorem proposition5 (o : Anchor G) (hu : U.Nonempty) (hs : U ⊆ X) :
    IsSearch X (figure X U) ↔ (fits X U).card = 1 := by
  have hx := hu.mono hs
  have cf : (figure X U).card = (fits X U).card :=
    card_image_of_injective _ (o.free hu)
  constructor
  · rintro ⟨A,B,T,h,e⟩
    obtain ⟨v,hv⟩ := h.active
    have size : ∀ D ∈ table X A B T, D.card = U.card := by
      intro D hd
      rw [← e] at hd
      obtain ⟨_,z,rfl⟩ := (mem_figure hu).mp hd
      exact shift_card _ _
    have a := size _ (h.black_mem hv)
    have b := size _ (h.white_mem hv)
    rw [shift_card] at a
    rw [card_sdiff (h.white hv), shift_card] at b
    have hfull : A.card + B.card = X.card := by
      have le := card_le_card (h.white hv)
      rw [shift_card] at le
      omega
    have full : ∀ z ∈ T, shift (A ∪ B) z = X := fun z hz =>
      eq_of_subset_of_card_le (h.fits z hz) (by rw [shift_card,card_union_of_disjoint h.sep,hfull])
    have uniq : table X A B T = {shift A v} := by
      ext E
      rw [mem_singleton]
      constructor
      · intro he
        obtain ⟨_,z,hz,ma,_⟩ := mem_table.mp he
        have ez := o.free h.mask ((full z hz).trans (full v hv).symm)
        subst z
        exact (eq_of_subset_of_card_le ma (by rw [size _ he,shift_card,a])).symm
      · rintro rfl; exact h.black_mem hv
    rw [← cf,e,uniq,card_singleton]
  · intro hc
    rw [hc] at cf
    obtain ⟨E,hE⟩ := card_eq_one.mp cf
    have he := (mem_figure hu).mp (show E ∈ figure X U by rw [hE]; simp)
    rw [hE]
    exact singleton_search hx he.1

end Grid

