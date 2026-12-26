import Grid.Translation

/-! Extreme layers recover the description. Instead of sorting, we align two
copies of a nonempty colour and use the trivial stabilizer of the shift set. -/
namespace Grid
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A B T E U V S P Q : Finset G} {v : G}

noncomputable def table (X A B T : Finset G) : Finset (Finset G) := by
  classical
  exact X.powerset.filter (Search A B T)

@[simp] theorem mem_table : E ∈ table X A B T ↔ E ⊆ X ∧ Search A B T E := by
  classical
  simp [table]

def Lower (f : Finset (Finset G)) (E : Finset G) : Prop :=
  E ∈ f ∧ ∀ D ∈ f, E.card ≤ D.card

def Upper (X : Finset G) (f : Finset (Finset G)) (W : Finset G) : Prop :=
  ∃ E ∈ f, W = X \ E ∧ ∀ D ∈ f, D.card ≤ E.card

theorem Valid.black_mem (h : Valid X A B T) (hv : v ∈ T) : shift A v ∈ table X A B T :=
  mem_table.mpr ⟨h.black hv, v, hv, Subset.rfl, shift_disjoint h.sep.symm _⟩

theorem Valid.white_mem (h : Valid X A B T) (hv : v ∈ T) :
    X \ shift B v ∈ table X A B T := by
  refine mem_table.mpr ⟨sdiff_subset _ _, v, hv, ?_, disjoint_sdiff⟩
  intro x hx
  exact mem_sdiff.mpr ⟨h.black hv hx, disjoint_left.mp (shift_disjoint h.sep v) hx⟩

theorem Matches.upper (h : Matches A B v E) (he : E ⊆ X) : E ⊆ X \ shift B v :=
  fun _ hx => mem_sdiff.mpr ⟨he hx,disjoint_left.mp h.2.symm hx⟩

theorem theorem1_weights (h : Valid X A B T) :
    (∃ E ∈ table X A B T, E.card = A.card) ∧
    (∃ E ∈ table X A B T, E.card = X.card - B.card) ∧
    ∀ E ∈ table X A B T, A.card ≤ E.card ∧ E.card ≤ X.card - B.card := by
  obtain ⟨v,hv⟩ := h.active
  refine ⟨⟨_,h.black_mem hv,shift_card _ _⟩, ⟨_,h.white_mem hv,?_⟩,?_⟩
  · rw [card_sdiff (h.white hv), shift_card]
  intro E he
  obtain ⟨hs,w,hw,hm⟩ := mem_table.mp he
  have hh := card_le_card (Matches.upper hm hs)
  rw [card_sdiff (h.white hw),shift_card] at hh
  exact ⟨by simpa using card_le_card hm.1, hh⟩

theorem theorem1_lower (h : Valid X A B T) :
    Lower (table X A B T) E ↔ E ∈ T.image (shift A) := by
  constructor
  · rintro ⟨he,hm⟩
    obtain ⟨_,v,hv,ma,_⟩ := mem_table.mp he
    exact mem_image.mpr ⟨v,hv,eq_of_subset_of_card_le ma (hm _ (h.black_mem hv))⟩
  · intro he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact ⟨h.black_mem hv,fun D hd => by rw [shift_card]; exact ((theorem1_weights h).2.2 D hd).1⟩

theorem theorem1_upper (h : Valid X A B T) :
    Upper X (table X A B T) E ↔ E ∈ T.image (shift B) := by
  constructor
  · rintro ⟨D,hd,rfl,hm⟩
    obtain ⟨hs,v,hv,ma⟩ := mem_table.mp hd
    have e := eq_of_subset_of_card_le (Matches.upper ma hs) (hm _ (h.white_mem hv))
    exact mem_image.mpr ⟨v,hv,by rw [e,Finset.sdiff_sdiff_eq_self (h.white hv)]⟩
  · intro he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    refine ⟨_,h.white_mem hv,(Finset.sdiff_sdiff_eq_self (h.white hv)).symm,fun D hd => ?_⟩
    rw [card_sdiff (h.white hv),shift_card]
    exact ((theorem1_weights h).2.2 D hd).2

theorem theorem1_size (o : Anchor G) (h : Valid X A B T) :
    max (T.image (shift A)).card (T.image (shift B)).card = T.card := by
  apply le_antisymm (max_le card_image_le card_image_le)
  obtain ⟨a,ha⟩ := h.mask
  rcases mem_union.mp ha with ha|hb
  · exact le_max_of_le_left (card_image_of_injective T (o.free ⟨a,ha⟩)).ge
  · exact le_max_of_le_right (card_image_of_injective T (o.free ⟨a,hb⟩)).ge

theorem absent_layer (t : T.Nonempty) : T.image (shift (∅ : Finset G)) = {∅} := by
  ext E
  obtain ⟨v,hv⟩ := t
  simp only [mem_image, empty_shift, mem_singleton]
  constructor
  · rintro ⟨_,_,rfl⟩; rfl
  · rintro rfl; exact ⟨v,hv,rfl⟩

theorem layer_align (o : Anchor G) (hu : U.Nonempty) (ht : T.Nonempty)
    (e : T.image (shift U) = S.image (shift V)) :
    ∃ z, V = shift U z ∧ T = shift S z := by
  obtain ⟨a,ha⟩ := ht
  have mem : shift U a ∈ S.image (shift V) := e ▸ mem_image_of_mem _ ha
  obtain ⟨b,hb,h⟩ := mem_image.mp mem
  have ev := shift_eq_iff.mp h
  rw [shift_shift] at ev
  refine ⟨_,ev,?_⟩
  rw [ev] at e
  have eq : S.image (shift (shift U (a + -b))) =
      (shift S (a + -b)).image (shift U) := by
    change _ = (S.image (· + (a + -b))).image (shift U)
    rw [image_image]
    apply image_congr
    intro x _
    simp [add_comm]
  rw [eq] at e
  exact image_injective (o.free hu) e

theorem remaining_colour (o : Anchor G) (ht : T.Nonempty)
    (e : T.image (shift U) = S.image (shift V)) {z : G} (h : T = shift S z) :
    V = shift U z := by
  have hs : S.Nonempty := nonempty_shift.mp (h ▸ ht)
  by_cases hu : U.Nonempty
  · obtain ⟨w,ev,et⟩ := layer_align o hu ht e
    rw [o.free hs (et.symm.trans h)] at ev
    exact ev
  rw [not_nonempty_iff_eq_empty.mp hu,absent_layer ht] at e
  obtain ⟨v,hv⟩ := hs
  have he : shift V v ∈ ({∅} : Finset (Finset G)) := e.symm ▸ mem_image_of_mem _ hv
  rw [not_nonempty_iff_eq_empty.mp hu, empty_shift]
  simpa using shift_eq_iff.mp (mem_singleton.mp he)

theorem theorem1_alignment (o : Anchor G) (h : Valid X A B T)
    (lo : T.image (shift A) = S.image (shift P))
    (hi : T.image (shift B) = S.image (shift Q)) :
    ∃ z, P = shift A z ∧ Q = shift B z ∧ T = shift S z := by
  obtain ⟨a,ha⟩ := h.mask
  rcases mem_union.mp ha with ha|hb
  · obtain ⟨z,ep,et⟩ := layer_align o ⟨a,ha⟩ h.active lo
    exact ⟨z,ep,remaining_colour o h.active hi et,et⟩
  · obtain ⟨z,eq,et⟩ := layer_align o ⟨a,hb⟩ h.active hi
    exact ⟨z,remaining_colour o h.active lo et,eq,et⟩

theorem theorem1_recovery (o : Anchor G) (h : Valid X A B T) (k : Valid X P Q S)
    (n : o.loc (A ∪ B) = 0) (m : o.loc (P ∪ Q) = 0)
    (lo : Lower (table X A B T) = Lower (table X P Q S))
    (hi : Upper X (table X A B T) = Upper X (table X P Q S)) :
    A = P ∧ B = Q ∧ T = S := by
  have l : T.image (shift A) = S.image (shift P) := by
    ext E; rw [← theorem1_lower h, ← theorem1_lower k, lo]
  have u : T.image (shift B) = S.image (shift Q) := by
    ext E; rw [← theorem1_upper h, ← theorem1_upper k, hi]
  obtain ⟨z,rfl,rfl,et⟩ := theorem1_alignment o h l u
  rw [← shift_union, o.move _ h.mask, n, zero_add] at m
  simpa [m] using et

theorem table_alignment (o : Anchor G) (h : Valid X A B T) (k : Valid X P Q S)
    (e : table X A B T = table X P Q S) :
    ∃ z, P = shift A z ∧ Q = shift B z ∧ T = shift S z := by
  apply theorem1_alignment o h
  · ext E; rw [← theorem1_lower h, ← theorem1_lower k, e]
  · ext E; rw [← theorem1_upper h, ← theorem1_upper k, e]

end Grid

