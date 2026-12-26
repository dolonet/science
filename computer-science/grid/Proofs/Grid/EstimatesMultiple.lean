import Grid.EstimatesSampleCounts
import Grid.EstimatesUniform

/-!
# The sample with two or more starts

A nonempty finite window and an equivariant choice of origin suffice
for the exact denominator and both set-theoretic comparisons. For a
rectangle we also identify the numerator by the full-face black count.
-/

namespace Grid.Estimates
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A B T : Finset G} {f : Finset (Finset G)}

def Several (X : Finset G) (f : Finset (Finset G)) : Prop :=
  ∃ A B T, Valid X A B T ∧ f = table X A B T ∧ 1 < T.card

noncomputable def multipleSample (X : Finset G) := by
  classical
  exact (searches X).filter (Several X)

theorem mem_multiple : f ∈ multipleSample X ↔ Several X f := by
  classical
  rw [multipleSample,mem_filter]
  exact ⟨And.right,fun ⟨A,B,T,h,e,hc⟩ =>
    ⟨mem_searches.mpr ⟨A,B,T,h,e⟩,A,B,T,h,e,hc⟩⟩

theorem several_iff (o : Anchor G) (h : Valid X A B T) :
    table X A B T ∈ multipleSample X ↔ 1 < T.card := by
  rw [mem_multiple]
  constructor
  · rintro ⟨P,Q,S,k,e,hc⟩
    obtain ⟨z,_,_,ht⟩ := table_alignment o h k e
    rwa [ht,shift_card]
  exact fun hc => ⟨A,B,T,h,rfl,hc⟩

theorem multiple_eq (o : Anchor G) (hx : X.Nonempty) :
    multipleSample X = searches X \ byStart X (o.norm {0}) := by
  ext f
  rw [mem_multiple,mem_sdiff,mem_searches]
  have hu := single_shift_shape o hx
  constructor
  · rintro ⟨A,B,T,h,rfl,ht⟩
    refine ⟨⟨A,B,T,h,rfl⟩,?_⟩
    intro hm
    obtain ⟨P,Q,k,eq⟩ := (mem_start hu).mp hm
    obtain ⟨z,_,_,eT⟩ := table_alignment o h k eq
    rw [eT,shift_card,Anchor.norm,shift_card,card_singleton] at ht
    exact lt_irrefl _ ht
  · rintro ⟨⟨A,B,T,h,rfl⟩,hf⟩
    refine ⟨A,B,T,h,rfl,?_⟩
    by_contra ht
    have hc := h.active.card_pos
    obtain ⟨v,hv⟩ := card_eq_one.mp (show T.card = 1 by omega)
    have he : o.norm T = o.norm {0} := by
      rw [hv]
      simpa [shift] using o.norm_shift (singleton_nonempty 0) v
    apply hf
    rw [← he]
    exact (mem_start (he.symm ▸ hu)).mpr
      ⟨_,_,h.rebase (o.loc T),(rebase_table ..).symm⟩

theorem multiple_card (o : Anchor G) (hx : X.Nonempty) :
    (multipleSample X).card + 3^X.card = (searches X).card+1 := by
  have ht := single_shift_shape o hx
  have hs : byStart X (o.norm {0}) ⊆ searches X := by
    rw [start_union o]
    exact fun f h => mem_biUnion.mpr ⟨_,ht,h⟩
  have hc := card_sdiff_add_card_eq_card hs
  rw [← multiple_eq o hx,card_byStart ht,Anchor.norm,
      fits_shift (singleton_nonempty _),shift_card,fits_one,shift_card] at hc
  have hp := Nat.one_le_pow X.card 3 (by decide)
  omega

theorem multiple_sub (o : Anchor G) (hx : 1 < X.card) :
    multipleSample X ⊂ sample X := by
  constructor
  · intro f hf
    obtain ⟨A,B,T,h,rfl,ht⟩ := mem_multiple.mp hf
    refine mem_sample.mpr ⟨⟨A,B,T,h,rfl⟩,?_⟩
    rcases A.eq_empty_or_nonempty with ha | ha
    · obtain ⟨v,hv,w,hw,hne⟩ := one_lt_card.mp ht
      have hs : ¬ X ⊆ shift (A ∪ B) v := by
        intro hm
        have he : shift (A ∪ B) v = X := Subset.antisymm (h.fits _ hv) hm
        have he' : shift (A ∪ B) w = X :=
          eq_of_subset_of_card_le (h.fits _ hw) (by rw [← he,shift_card,shift_card])
        exact hne (o.free h.mask (he.trans he'.symm))
      obtain ⟨x,hx',hm⟩ : ∃ x ∈ X, x ∉ shift (A ∪ B) v := by
        by_contra hf
        exact hs (fun x hx => by by_contra h'; exact hf ⟨x,hx,h'⟩)
      simp only [ha,empty_union] at hm
      exact ⟨{x},mem_table.mpr ⟨singleton_subset_iff.mpr hx',
        v,hv,by simp [Matches,ha,hm]⟩,singleton_nonempty _,by rwa [fits_one,shift_card]⟩
    exact (movable_black h ha).mpr (ht.trans_le (card_le_card (h.allowed.trans (h.fitsBlack ha))))
  · intro hs
    obtain ⟨x,hx'⟩ := card_pos.mp (by omega : 0 < X.card)
    have h : Valid X {x} ∅ {0} := ⟨by simp,by simp,by simp,by simp [hx']⟩
    have hm : table X {x} ∅ {0} ∈ sample X :=
      mem_sample.mpr ⟨⟨_,_,_,h,rfl⟩,(movable_black h (singleton_nonempty _)).mpr
        (by rwa [fits_one,shift_card])⟩
    have ht := (several_iff o h).mp (hs hm)
    simp at ht

theorem shared_numerator (o : Anchor G) (hx : 1 < X.card) :
    multipleSample X ∩ good X = sample X ∩ good X := by
  apply Subset.antisymm (inter_subset_inter (multiple_sub o hx).1 Subset.rfl)
  intro f hf
  obtain ⟨hm,hg⟩ := mem_inter.mp hf
  obtain ⟨A,B,T,h,rfl⟩ := (mem_sample.mp hm).1
  obtain ⟨ha,hT⟩ := (theorem4_simple o h).mp (mem_good.mp hg).2
  exact mem_inter.mpr ⟨(several_iff o h).mpr
    (by rw [hT]; exact (movable_black h ha).mp (mem_sample.mp hm).2),hg⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}

theorem multiple_ratio (hn : ∀ i, 1 ≤ n i) (hx : 1 < volume n) :
    let X := screen n
    ((multipleSample X ∩ good X).card:ℚ) / (multipleSample X).card =
      (((good X).card:ℚ) - spanningBlack n) / ((searches X).card - (3:ℚ)^volume n + 1) := by
  have hh : 1 < (screen n).card := by rwa [screen_card]
  have he := sample_numerator (n:=n) hn
  have hc := multiple_card (axes ι) (card_pos.mp (by omega : 0 < (screen n).card))
  rw [screen_card] at hc
  dsimp only
  rw [shared_numerator (axes ι) hh]
  congr 1
  · rw [eq_sub_iff_add_eq]
    exact_mod_cast he
  · have h : ((multipleSample (screen n)).card:ℚ) + 3^volume n =
        (searches (screen n)).card + 1 := by exact_mod_cast hc
    linarith only [h]

end Grid.Estimates
