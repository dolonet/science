import Grid.LossWindowDisplacements
import Grid.Weights

/-! Single-position failures counted by their black cells. -/

namespace Grid
open Finset

variable {G : Type} [AddCommGroup G] [DecidableEq G] {X A B : Finset G}
variable {f : Finset (Finset G)} {o : Anchor G}

/-- A black set may fail at one position if it lies in an overlap with a
nonzero displacement. This includes the empty black set. -/
def badBlack (X : Finset G) : Finset (Finset G) :=
  (deltas X).biUnion fun z => (X ∩ shift X z).powerset

theorem mem_badBlack : A ∈ badBlack X ↔ ∃ z ∈ deltas X, A ⊆ X ∩ shift X z := by
  simp [badBlack]

theorem badBlack_subset (hA : A ∈ badBlack X) : A ⊆ X := by
  obtain ⟨_,_,h⟩ := mem_badBlack.mp hA
  exact h.trans (inter_subset_left ..)

theorem mem_single_start (o : Anchor G) (hn : X.Nonempty) :
    f ∈ byStart X (o.norm {0}) ↔ ∃ A B, Valid X A B {0} ∧ f = table X A B {0} := by
  rw [mem_start (Estimates.single_shift_shape o hn)]
  let v := o.loc ({0} : Finset G)
  have he : shift (o.norm ({0} : Finset G)) v = {0} := by
    simp [Anchor.norm,v]
  constructor
  · rintro ⟨A,B,h,rfl⟩
    have hh := h.rebase (-v)
    have htab := rebase_table X A B (o.norm {0}) (-v)
    rw [neg_neg,he] at hh htab
    exact ⟨_,_,hh,htab.symm⟩
  · rintro ⟨A,B,h,rfl⟩
    exact ⟨_,_,h.rebase v,(rebase_table X A B {0} v).symm⟩

private theorem single_valid (hA : A ⊆ X) (hB : B ⊆ X \ A)
    (hne : (A,B) ≠ (∅,∅)) : Valid X A B {0} := by
  refine ⟨disjoint_left.mpr (fun x ha hb => (mem_sdiff.mp (hB hb)).2 ha),?_ ,
    singleton_nonempty _, ?_⟩
  · by_contra hn
    have h := not_nonempty_iff_eq_empty.mp hn
    have hA' : A = ∅ := Subset.antisymm (h ▸ subset_union_left A B) (empty_subset _)
    have hB' : B = ∅ := Subset.antisymm (h ▸ subset_union_right A B) (empty_subset _)
    exact hne (Prod.ext hA' hB')
  · intro v hv
    rw [mem_singleton.mp hv, shift_zero]
    exact union_subset hA (hB.trans (sdiff_subset ..))

/-- The actual dictionary criterion at one position is exactly the overlap
test on the black cells, when the window has at least two cells. -/
theorem single_failure_iff (o : Anchor G) (hn : 1 < X.card) (h : Valid X A B {0}) :
    ¬ Dictionary X (table X A B {0}) ↔ A ∈ badBlack X := by
  have hX : A ⊆ X := by simpa using h.black (mem_singleton_self 0)
  rw [theorem4_simple o h,mem_badBlack]
  constructor
  · intro hbad
    rcases A.eq_empty_or_nonempty with rfl | ha
    · obtain ⟨z,hz,_⟩ := boundary_attaining o hn
      exact ⟨z,hz,empty_subset _⟩
    · have hnot : ¬ fits X A ⊆ ({0} : Finset G) := fun hsub =>
        hbad ⟨ha,Subset.antisymm (h.allowed.trans (h.fitsBlack ha)) hsub⟩
      obtain ⟨z,hz,hnz⟩ := not_subset.mp hnot
      have hh := shift_subset_iff.mp ((fits_iff ha).mp hz)
      have hs := subset_inter hX hh
      refine ⟨-z,mem_deltas.mpr ⟨neg_ne_zero.mpr (by simpa using hnz),ha.mono hs⟩,hs⟩
  · rintro ⟨z,hz,hsub⟩ ⟨ha,he⟩
    have hh := (fits_iff ha).mpr ((shift_subset_iff (v:=-z)).mpr
      (by simpa using hsub.trans (inter_subset_right ..)))
    rw [← he,mem_singleton] at hh
    exact (mem_deltas.mp hz).1 (neg_eq_zero.mp hh)

/-- Ordered black and white labels with a specified family of black sets,
including the all-free label if that family contains the empty set. -/
def singleLabels (X : Finset G) (C : Finset (Finset G)) : Finset (Finset G × Finset G) :=
  C.biUnion fun A => ({A} : Finset (Finset G)) ×ˢ (X \ A).powerset

theorem mem_singleLabels {C : Finset (Finset G)} :
    (A,B) ∈ singleLabels X C ↔ A ∈ C ∧ B ⊆ X \ A := by
  simp [singleLabels,mem_biUnion,mem_product,mem_powerset]

theorem singleLabels_card (X : Finset G) (C : Finset (Finset G))
    (hC : C ⊆ X.powerset) :
    (singleLabels X C).card = ∑ A ∈ C, 2^(X.card-A.card) := by
  unfold singleLabels
  rw [card_biUnion]
  · apply sum_congr rfl
    intro A hA
    rw [card_product,card_singleton,one_mul,card_powerset,card_sdiff (mem_powerset.mp (hC hA))]
  · intro A _ B _ hne
    exact disjoint_left.mpr fun p ha hb => hne
      ((mem_singleton.mp (mem_product.mp ha).1).symm.trans (mem_singleton.mp (mem_product.mp hb).1))

private theorem fixed_single_injective (o : Anchor G)
    {A B P Q : Finset G} (h : Valid X A B {0}) (k : Valid X P Q {0})
    (he : table X A B {0} = table X P Q {0}) : A = P ∧ B = Q := by
  obtain ⟨v,hp,hq,hv⟩ := table_alignment o h k he
  have hh : v ∈ ({0} : Finset G) := by
    rw [hv]
    simp [shift]
  obtain rfl := mem_singleton.mp hh
  simpa using And.intro hp.symm hq.symm

/-- Count actual failing single-position searches, with the added 1
accounting for the all-free label in the overlap count. -/
theorem single_failure_count (o : Anchor G) (hn : 1 < X.card) :
    (byStart X (o.norm {0}) \ good X).card + 1 =
      ∑ A ∈ badBlack X, 2^(X.card-A.card) := by
  classical
  have hX : X.Nonempty := card_pos.mp (by omega)
  let L := singleLabels X (badBlack X)
  let E := L.erase (∅,∅)
  let encode := fun p : Finset G × Finset G => table X p.1 p.2 {0}
  have hlabels {p : Finset G × Finset G} (hp : p ∈ E) :
      p.1 ∈ badBlack X ∧ Valid X p.1 p.2 {0} := by
    obtain ⟨hne,hl⟩ := mem_erase.mp hp
    obtain ⟨hbad,hB⟩ := mem_singleLabels.mp hl
    exact ⟨hbad,single_valid (badBlack_subset hbad) hB hne⟩
  have hset : byStart X (o.norm {0}) \ good X = E.image encode := by
    ext f
    rw [mem_sdiff,mem_single_start o hX,mem_image]
    constructor
    · rintro ⟨⟨A,B,h,rfl⟩,hbad⟩
      have hbad' : ¬ Dictionary X (table X A B {0}) := fun hd =>
        hbad (mem_good.mpr ⟨⟨A,B,{0},h,rfl⟩,hd⟩)
      have hA := (single_failure_iff o hn h).mp hbad'
      have hB : B ⊆ X \ A := fun x hx => mem_sdiff.mpr
        ⟨by simpa using h.white (mem_singleton_self 0) (shifted hx 0),
          disjoint_left.mp h.sep.symm hx⟩
      have hne : (A,B) ≠ (∅,∅) := by
        intro he
        have hh := h.mask
        simp [show A = ∅ from congrArg Prod.fst he,show B = ∅ from congrArg Prod.snd he] at hh
      exact ⟨(A,B),mem_erase.mpr ⟨hne,mem_singleLabels.mpr ⟨hA,hB⟩⟩,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨ha,hv⟩ := hlabels hp
      exact ⟨⟨_,_,hv,rfl⟩,fun hg => ((single_failure_iff o hn hv).mpr ha) (mem_good.mp hg).2⟩
  have hinj : Set.InjOn encode E := by
    intro p hp q hq he
    obtain ⟨hA,hB⟩ := fixed_single_injective o (hlabels hp).2 (hlabels hq).2 he
    exact Prod.ext hA hB
  have hfree : (∅,∅) ∈ L := by
    obtain ⟨z,hz,_⟩ := boundary_attaining o hn
    exact mem_singleLabels.mpr ⟨mem_badBlack.mpr ⟨z,hz,empty_subset _⟩,empty_subset _⟩
  rw [hset,card_image_of_injOn hinj,show E.card + 1 = L.card from card_erase_add_one hfree,
    singleLabels_card X (badBlack X) (fun _ ha => mem_powerset.mpr (badBlack_subset ha))]

/-- Probability mass of black sets lying in a prescribed subset of the
window, under independent uniform three-colour labels. -/
theorem black_subset_mass (X U : Finset G) (hU : U ⊆ X) :
    (∑ A ∈ U.powerset, weight 1 2 (3^X.card) X A) =
      (2/3:ℚ)^(X.card-U.card) := by
  have he : X \ (X \ U) = U := by
    ext x
    simp only [mem_sdiff]
    constructor
    · rintro ⟨hx,hh⟩
      by_contra hn
      exact hh ⟨hx,hn⟩
    · intro hx
      exact ⟨hU hx,fun hh => hh.2 hx⟩
  have h := wt_miss_ratio 1 2 (by norm_num) (sdiff_subset (s:=X) (t:=U))
  rw [he,card_sdiff hU] at h
  norm_num at h
  rwa [div_pow]

theorem single_failure_mass (o : Anchor G) (hn : 1 < X.card) :
    (((byStart X (o.norm {0}) \ good X).card:ℚ)/3^X.card) =
      (∑ A ∈ badBlack X, weight 1 2 (3^X.card) X A) - (1/3:ℚ)^X.card := by
  have h := single_failure_count o hn
  have hq : ((byStart X (o.norm {0}) \ good X).card:ℚ) + 1 =
      ∑ A ∈ badBlack X, (2:ℚ)^(X.card-A.card) := by exact_mod_cast h
  simp only [weight,one_pow,one_mul,← sum_div,← hq,add_div,one_div_pow]
  ring

end Grid
