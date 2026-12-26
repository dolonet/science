import Grid.Black

/-! Theorem 8 as a strict inequality of cardinalities, without division.
All samples below are sets of distinct truth tables. -/
namespace Grid
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A B T U S P : Finset G} {v : G} {f : Finset (Finset G)}
variable {o : Anchor G}

def Movable (X : Finset G) (f : Finset (Finset G)) : Prop :=
  ∃ E ∈ f, E.Nonempty ∧ 1 < (fits X E).card

noncomputable def sample (X : Finset G) : Finset (Finset (Finset G)) := by
  classical
  exact (searches X).filter (Movable X)

theorem mem_sample : f ∈ sample X ↔ IsSearch X f ∧ Movable X f := by
  classical
  simp [sample]

theorem movable_black (h : Valid X A B T) (ha : A.Nonempty) :
    Movable X (table X A B T) ↔ 1 < (fits X A).card := by
  constructor
  · rintro ⟨E,he,hne,hm⟩
    obtain ⟨_,v,_,hv,_⟩ := mem_table.mp he
    have le : fits X E ⊆ fits X (shift A v) :=
      fun z hz => (fits_iff (nonempty_shift.mpr ha)).mpr
        ((shift_subset hv z).trans ((fits_iff hne).mp hz))
    have hc := card_le_card le
    rw [fits_shift ha,shift_card] at hc
    exact lt_of_lt_of_le hm hc
  · intro hm
    obtain ⟨v,hv⟩ := h.active
    exact ⟨_,h.black_mem hv,nonempty_shift.mpr ha,by rwa [fits_shift ha,shift_card]⟩

def movableShapes (o : Anchor G) (X : Finset G) :=
  (shapes o X).filter (fun A => 1 < (fits X A).card)

noncomputable def groupOf (X A : Finset G) :=
  (subsets (fits X A)).biUnion (whites X A)

theorem group_count (ha : A ∈ shapes o X) :
    (groupOf X A).card = ∑ T ∈ subsets (fits X A), 2^((fits X T).card - A.card) := by
  rw [groupOf,card_biUnion (fun _ ht _ hs hne => disj_whites ha ha ht hs (Or.inr hne))]
  exact sum_congr rfl fun _ ht => card_whites ha ht

theorem group_disjoint (ha : A ∈ shapes o X) (hp : P ∈ shapes o X)
    (hne : A ≠ P) : Disjoint (groupOf X A) (groupOf X P) := by
  apply disjoint_left.mpr
  intro f h k
  obtain ⟨T,ht,hf⟩ := mem_biUnion.mp h
  obtain ⟨S,hs,hg⟩ := mem_biUnion.mp k
  exact disjoint_left.mp (disj_whites ha hp ht hs (Or.inl hne)) hf hg

theorem good_movable (o : Anchor G) (X : Finset G) :
    (sample X ∩ good X).card =
      ∑ A ∈ movableShapes o X, (whites X A (fits X A)).card := by
  have eq : sample X ∩ good X =
      (movableShapes o X).biUnion (fun A => whites X A (fits X A)) := by
    ext f
    rw [mem_inter,good_as_union o,mem_biUnion,mem_biUnion]
    constructor
    · rintro ⟨hf,A,ha,hw⟩
      have ne := (mem_shapes.mp ha).1
      obtain ⟨B,hv,rfl⟩ := (mem_whites (full_choice ha) ne).mp hw
      exact ⟨A,mem_filter.mpr ⟨ha,(movable_black hv ne).mp (mem_sample.mp hf).2⟩,hw⟩
    · rintro ⟨A,hm,hw⟩
      obtain ⟨ha,lt⟩ := mem_filter.mp hm
      have ne := (mem_shapes.mp ha).1
      obtain ⟨B,hv,rfl⟩ := (mem_whites (full_choice ha) ne).mp hw
      exact ⟨mem_sample.mpr ⟨⟨_,_,_,hv,rfl⟩,(movable_black hv ne).mpr lt⟩,A,ha,hw⟩
  rw [eq]
  apply card_biUnion
  intro A h P k he
  have ha := (mem_filter.mp h).1
  have hp := (mem_filter.mp k).1
  exact disj_whites ha hp (full_choice ha) (full_choice hp) (Or.inl he)

theorem fits_one (X : Finset G) (v : G) : fits X {v} = shift X (-v) := by
  ext x
  rw [fits_iff (singleton_nonempty v)]
  simp [shift,add_comm,sub_eq_add_neg,← eq_sub_iff_add_eq]

theorem white_extra (hx : 1 < X.card) :
    ∃ f ∈ sample X, ∅ ∈ f := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp hx
  have h : Valid X ∅ {a} {0} := ⟨by simp,by simp,by simp,by simp [ha]⟩
  refine ⟨_,mem_sample.mpr ⟨⟨_,_,_,h,rfl⟩, {b},?_,singleton_nonempty _,?_⟩,?_⟩
  · exact mem_table.mpr ⟨by simpa using hb,0,mem_singleton_self _,by simp [Matches,ne,Ne.symm ne]⟩
  · rwa [fits_one,shift_card]
  · simpa using h.black_mem (mem_singleton_self 0)

theorem all_groups_lt (o : Anchor G) (hx : 1 < X.card) :
    (∑ A ∈ movableShapes o X, (groupOf X A).card) < (sample X).card := by
  let L := (movableShapes o X).biUnion (groupOf X)
  have hc : L.card = ∑ A ∈ movableShapes o X, (groupOf X A).card :=
    card_biUnion fun _ ha _ hp => group_disjoint (mem_filter.mp ha).1 (mem_filter.mp hp).1
  have incl : ∀ f ∈ L, f ∈ sample X ∧ ∅ ∉ f := by
    intro f hf
    obtain ⟨A,hm,hg⟩ := mem_biUnion.mp hf
    obtain ⟨ha,hc⟩ := mem_filter.mp hm
    obtain ⟨T,ht,hw⟩ := mem_biUnion.mp hg
    have ne := (mem_shapes.mp ha).1
    obtain ⟨B,hv,rfl⟩ := (mem_whites ht ne).mp hw
    refine ⟨mem_sample.mpr ⟨⟨_,_,_,hv,rfl⟩,(movable_black hv ne).mpr hc⟩,?_⟩
    intro he
    obtain ⟨_,v,_,ma,_⟩ := mem_table.mp he
    exact not_nonempty_empty ((nonempty_shift.mpr ne).mono ma)
  rw [← hc]
  apply card_lt_card
  refine ⟨fun _ h => (incl _ h).1,?_⟩
  obtain ⟨f,hf,he⟩ := white_extra hx
  exact fun sub => (incl f (sub hf)).2 he

def BoundaryBound (X : Finset G) (b : ℕ) : Prop :=
  ∀ z : G, z ≠ 0 → b + (X ∩ shift X z).card ≤ X.card

theorem boundary_loss {b : ℕ} (hb : BoundaryBound X b) (ht : 1 < T.card) :
    b + (fits X T).card ≤ X.card := by
  obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp ht
  have ht' : T.Nonempty := ⟨v,hv⟩
  have h := (dual_fits ht').mp (Subset.rfl : fits X T ⊆ fits X T)
  have hh : shift (fits X T) v ⊆ X ∩ shift X (v-w) := by
    apply subset_inter (h v hv)
    have sub := shift_subset (h w hw) (v-w)
    rw [shift_shift,show w+(v-w) = v by rw [add_comm,sub_add_cancel]] at sub
    exact sub
  have hc := card_le_card hh
  rw [shift_card] at hc
  exact (Nat.add_le_add_left hc b).trans (hb _ (sub_ne_zero.mpr ne))

theorem group_lower (ha : A ∈ shapes o X) (hl : 1 < (fits X A).card) :
    (whites X A (fits X A)).card + (fits X A).card * 2^(X.card - A.card) ≤
      (groupOf X A).card := by
  let J := (fits X A).image (fun v => ({v} : Finset G))
  have sub : insert (fits X A) J ⊆ subsets (fits X A) := by
    intro S hs
    rcases mem_insert.mp hs with e | h
    · rw [e]; exact full_choice ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact mem_subsets.mpr ⟨singleton_nonempty _,singleton_subset_iff.mpr hv⟩
  have hn : fits X A ∉ J := by
    intro h
    obtain ⟨v,_,eq⟩ := mem_image.mp h
    rw [← eq,card_singleton] at hl
    exact lt_irrefl _ hl
  have counts : ∀ v ∈ fits X A, (whites X A {v}).card = 2^(X.card-A.card) := by
    intro v hv
    have hh := mem_subsets.mpr ⟨singleton_nonempty _,singleton_subset_iff.mpr hv⟩
    rw [card_whites ha hh,fits_one,shift_card]
  have e : (∑ S ∈ J, (whites X A S).card) = (fits X A).card * 2^(X.card-A.card) := by
    dsimp only [J]
    rw [sum_image (by intro x _ y _ he; simpa using he)]
    rw [sum_congr rfl counts,sum_const,smul_eq_mul]
  unfold groupOf
  rw [card_biUnion (fun _ ht _ hs hne => disj_whites ha ha ht hs (Or.inr hne)),← e,← sum_insert (f := fun S => (whites X A S).card) hn]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

theorem group_bound (ha : A ∈ shapes o X) (hl : 1 < (fits X A).card)
    {b : ℕ} (hb : BoundaryBound X b) :
    (1+2^(b+1)) * (whites X A (fits X A)).card ≤ (groupOf X A).card := by
  have loss := boundary_loss hb hl
  have le := card_le_card ((dual_subset (mem_shapes.mp ha).2.2 (mem_shapes.mp ha).1).mp
    (Subset.rfl : fits X A ⊆ fits X A))
  apply le_trans _ (group_lower ha hl)
  rw [add_mul,one_mul]
  apply Nat.add_le_add_left
  rw [card_whites ha (full_choice ha),pow_succ,mul_comm (2^b),mul_assoc,← pow_add]
  exact Nat.mul_le_mul hl (Nat.pow_le_pow_right (by decide) (by omega))

theorem theorem8 (o : Anchor G) (hx : 1 < X.card) {b : ℕ} (hb : BoundaryBound X b) :
    (1 + 2^(b+1)) * (sample X ∩ good X).card < (sample X).card := by
  rw [good_movable o,mul_sum]
  exact lt_of_le_of_lt (sum_le_sum (fun _ h =>
    group_bound (mem_filter.mp h).1 (mem_filter.mp h).2 hb)) (all_groups_lt o hx)

end Grid

