import Grid.Shapes
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Section 7.3. Approximation by a dictionary of whole figures

A ranking is specified by its cut rather than by a tie-breaking order.
With budget r the selected set consists of min(r,k) largest positive gains.
We prove the minimum error and its attainment by actual whole figures.
-/

namespace Grid.Approximation
open Finset

section Ranking
variable {α : Type} [DecidableEq α]

def positive (s : Finset α) (w : α → ℕ) := s.filter (fun x => 0 < w x)

structure Top (s : Finset α) (w : α → ℕ) (r : ℕ) (p : Finset α) : Prop where
  subset : p ⊆ positive s w
  size : p.card = min r (positive s w).card
  beats : ∀ i ∈ p, ∀ j ∈ s, j ∉ p → w j ≤ w i

theorem top_exists (s : Finset α) (w : α → ℕ) (r : ℕ) :
    ∃ p, Top s w r p := by
  let k := positive s w
  let family := k.powerset.filter (fun p => p.card ≤ r)
  have he : ∅ ∈ family := by simp [family]
  obtain ⟨p,hp,best⟩ := exists_max_image family (fun p => p.sum w) ⟨_,he⟩
  obtain ⟨hsub,hr⟩ := mem_filter.mp hp
  have sub := mem_powerset.mp hsub
  change p.card ≤ r at hr
  have hc : p.card ≤ k.card := card_le_card sub
  refine ⟨p,sub, le_antisymm (le_min hr hc) ?_,?_⟩
  · change min r k.card ≤ p.card
    by_contra bad
    have cap : p.card + 1 ≤ r := by omega
    have missing : ¬ k ⊆ p := fun h => by have := card_le_card h; omega
    obtain ⟨x,hx⟩ := sdiff_nonempty.mpr missing
    obtain ⟨hxk,hxp⟩ := mem_sdiff.mp hx
    have hpos : 0 < w x := (mem_filter.mp hxk).2
    have hplus := best (insert x p) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hxk sub),by rwa [card_insert_of_not_mem hxp]⟩)
    rw [sum_insert hxp] at hplus
    change w x + (∑ i ∈ p, w i) ≤ (∑ i ∈ p, w i) at hplus
    omega
  · intro i hi j hj hjp
    by_contra bad
    have jp : j ∈ k := mem_filter.mpr ⟨hj,by omega⟩
    have jne : j ∉ p.erase i := fun e => hjp (mem_erase.mp e).2
    have hp1 : 0 < p.card := card_pos.mpr ⟨i,hi⟩
    have cap : (insert j (p.erase i)).card ≤ r := by
      rw [card_insert_of_not_mem jne,card_erase_of_mem hi]
      omega
    have hswap := best (insert j (p.erase i)) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset jp ((erase_subset _ _).trans sub)),cap⟩)
    rw [sum_insert jne, ← add_sum_erase p w hi] at hswap
    exact bad (Nat.le_of_add_le_add_right hswap)

theorem Top.bound {s p : Finset α} {w : α → ℕ} {r : ℕ} (a : Top s w r p)
    {q : Finset α} (hq : q ⊆ s) (hr : q.card ≤ r) :
    q.sum w ≤ p.sum w := by
  by_cases full : (positive s w).card ≤ r
  · have eq := eq_of_subset_of_card_le a.subset
      (show (positive s w).card ≤ p.card by rw [a.size,min_eq_right full])
    rw [eq]
    have zero : ∑ i ∈ q, w i = ∑ i ∈ positive q w, w i := by
      unfold positive
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      split <;> omega
    rw [zero]
    apply sum_le_sum_of_subset
    intro x hx
    exact mem_filter.mpr ⟨hq (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have hp := a.size.trans (min_eq_left (le_of_not_ge full))
  have card : (q \ p).card ≤ (p \ q).card := by
    have hl := card_sdiff_add_card (s:=q) (t:=p)
    have hh := card_sdiff_add_card (s:=p) (t:=q)
    rw [union_comm] at hl
    omega
  have main : (q \ p).sum w ≤ (p \ q).sum w := by
    by_cases ne : (q \ p).Nonempty
    · obtain ⟨j,hj,best⟩ := exists_max_image _ w ne
      obtain ⟨hjq,hjp⟩ := mem_sdiff.mp hj
      calc
        _ ≤ ∑ _x ∈ q \ p, w j := sum_le_sum best
        _ = (q \ p).card * w j := sum_const_nat fun _ _ => rfl
        _ ≤ (p \ q).card * w j := Nat.mul_le_mul_right _ card
        _ = ∑ _x ∈ p \ q, w j := (sum_const_nat fun _ _ => rfl).symm
        _ ≤ _ := sum_le_sum fun i hi => a.beats i (mem_sdiff.mp hi).1 j (hq hjq) hjp
    · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
      exact Nat.zero_le _
  have splitQ := sum_sdiff (f:=w) (inter_subset_left q p)
  have splitP := sum_sdiff (f:=w) (inter_subset_left p q)
  have remove : ∀ (u v : Finset α), u \ (u ∩ v) = u \ v := by
    intro u v
    ext x
    by_cases hx : x ∈ u <;> simp [hx]
  rw [remove] at splitQ
  rw [remove,inter_comm] at splitP
  rw [← splitQ,← splitP]
  exact Nat.add_le_add_right main _

end Ranking


variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X C E : Finset G} {Y D p : Finset (Finset G)}

def group (o : Anchor G) (X C : Finset G) :=
  (subsets X).filter (fun E => o.norm E = C)

def hits (Y S : Finset (Finset G)) := (S.filter (· ∈ Y)).card

def gain (o : Anchor G) (X : Finset G) (Y : Finset (Finset G)) (C : Finset G) :=
  2 * hits Y (group o X C) - (group o X C).card

def errors (X : Finset G) (Y D : Finset (Finset G)) : ℕ :=
  ∑ E ∈ X.powerset, if E ∈ D.biUnion (figure X) then (if E ∈ Y then 0 else 1)
    else (if E ∈ Y then 1 else 0)

theorem covered (o : Anchor G) (hd : D ⊆ subsets X) :
    E ∈ D.biUnion (figure X) ↔ E ∈ subsets X ∧ o.norm E ∈ D.image o.norm := by
  constructor
  · intro h
    obtain ⟨U,hu,h⟩ := mem_biUnion.mp h
    have ne := (mem_subsets.mp (hd hu)).1
    obtain ⟨hx,v,rfl⟩ := (mem_figure ne).mp h
    exact ⟨mem_subsets.mpr ⟨nonempty_shift.mpr ne,hx⟩,
      mem_image.mpr ⟨U,hu,(o.same ne).mpr ⟨v,rfl⟩⟩⟩
  · rintro ⟨h,hc⟩
    obtain ⟨U,hu,eq⟩ := mem_image.mp hc
    have ne := (mem_subsets.mp (hd hu)).1
    exact mem_biUnion.mpr ⟨U,hu,(mem_figure ne).mpr
      ⟨(mem_subsets.mp h).2,(o.same ne).mp eq⟩⟩

theorem realize (o : Anchor G) (hp : p ⊆ shapes o X) :
    ∃ D, D ⊆ subsets X ∧ D.image o.norm = p ∧ D.card = p.card := by
  classical
  have ex : ∀ C, ∃ E, C ∈ p → E ∈ subsets X ∧ o.norm E = C := by
    intro C
    by_cases hc : C ∈ p
    · obtain ⟨E,he⟩ := mem_image.mp (hp hc)
      exact ⟨E,fun _ => he⟩
    exact ⟨∅,fun h => False.elim (hc h)⟩
  let f := fun C => (ex C).choose
  have spec : ∀ C ∈ p, f C ∈ subsets X ∧ o.norm (f C) = C :=
    fun C => (ex C).choose_spec
  refine ⟨p.image f,image_subset_iff.mpr fun C hc => (spec C hc).1,?_,?_⟩
  · rw [image_image,show p.image (o.norm ∘ f) = p.image id from
      image_congr (fun C hc => (spec C hc).2), image_id]
  · apply card_image_iff.mpr
    intro i hi j hj eq
    exact (spec i hi).2.symm.trans ((congrArg o.norm eq).trans (spec j hj).2)

theorem splitErrors (o : Anchor G) (hd : D ⊆ subsets X) (Y : Finset (Finset G)) :
    errors X Y D = (if ∅ ∈ Y then 1 else 0) +
      ∑ C ∈ shapes o X, if C ∈ D.image o.norm
        then (group o X C).card - hits Y (group o X C)
        else hits Y (group o X C) := by
  unfold errors
  rw [← add_sum_erase X.powerset _ (by simp : ∅ ∈ X.powerset)]
  congr 1
  · simp [covered o hd,mem_subsets]
  rw [← show subsets X = X.powerset.erase ∅ from rfl,← sum_fiberwise_of_maps_to
    (show ∀ E ∈ subsets X, o.norm E ∈ shapes o X from fun _ he => mem_image_of_mem _ he)]
  apply sum_congr rfl
  intro C _
  by_cases hc : C ∈ D.image o.norm
  · rw [if_pos hc]
    let S := group o X C
    have splitC : S.card - hits Y S = (S.filter (· ∉ Y)).card := by
      have ht := filter_card_add_filter_neg_card_eq_card (s:=S) (fun E => E ∈ Y)
      exact Nat.sub_eq_of_eq_add (ht.symm.trans (add_comm _ _))
    rw [splitC,card_filter]
    apply sum_congr rfl
    intro E he
    obtain ⟨hx,eq⟩ := mem_filter.mp he
    by_cases hy : E ∈ Y <;> simp [covered o hd,hx,eq,hc,hy]
  · rw [if_neg hc,hits,card_filter]
    apply sum_congr rfl
    intro E he
    obtain ⟨hx,eq⟩ := mem_filter.mp he
    simp [covered o hd,hx,eq,hc]


theorem partitionY (o : Anchor G) (hy : Y ⊆ X.powerset) :
    Y.card = (if ∅ ∈ Y then 1 else 0) + ∑ C ∈ shapes o X, hits Y (group o X C) := by
  have he : errors X Y ∅ = Y.card := by
    simp only [errors,biUnion_empty,not_mem_empty,if_false]
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr hy]
  rw [← he,splitErrors o (empty_subset _)]
  simp

theorem costPlusGain (o : Anchor G) (hd : D ⊆ subsets X) (Y : Finset (Finset G)) :
    errors X Y D + (D.image o.norm).sum (gain o X Y) =
      (if ∅ ∈ Y then 1 else 0) + ∑ C ∈ shapes o X,
        ((if C ∈ D.image o.norm then (group o X C).card - hits Y (group o X C)
          else hits Y (group o X C)) + if C ∈ D.image o.norm then gain o X Y C else 0) := by
  have hs : D.image o.norm ⊆ shapes o X := image_subset_image hd
  rw [splitErrors o hd,add_assoc,sum_add_distrib,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr hs]

theorem budgetBound {o : Anchor G} {r : ℕ} (hy : Y ⊆ X.powerset)
    (ht : Top (shapes o X) (gain o X Y) r p) (hd : D ⊆ subsets X) (hr : D.card ≤ r) :
    Y.card - p.sum (gain o X Y) ≤ errors X Y D := by
  apply Nat.sub_le_iff_le_add.mpr
  refine le_trans ?_ (Nat.add_le_add_left
    (ht.bound (image_subset_image hd) (card_image_le.trans hr)) _)
  rw [costPlusGain o hd,partitionY o hy]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro C _
  unfold gain
  by_cases hc : C ∈ D.image o.norm
  · rw [if_pos hc,if_pos hc]
    omega
  · rw [if_neg hc,if_neg hc,add_zero]

theorem budgetAttained {o : Anchor G} {r : ℕ} (hy : Y ⊆ X.powerset)
    (ht : Top (shapes o X) (gain o X Y) r p) :
    ∃ D, D ⊆ subsets X ∧ D.card ≤ r ∧ errors X Y D = Y.card - p.sum (gain o X Y) := by
  obtain ⟨D,hd,he,hc⟩ := realize o (ht.subset.trans (filter_subset _ _))
  refine ⟨D,hd,by rw [hc,ht.size]; exact min_le_left ..,?_⟩
  have balance : errors X Y D + p.sum (gain o X Y) = Y.card := by
    rw [← he,costPlusGain o hd,partitionY o hy,he]
    congr 1
    apply sum_congr rfl
    intro C _
    by_cases h : C ∈ p
    · have hpos : 0 < gain o X Y C := (mem_filter.mp (ht.subset h)).2
      have hh : hits Y (group o X C) ≤ (group o X C).card := card_filter_le ..
      rw [if_pos h,if_pos h]
      unfold gain at *
      omega
    · rw [if_neg h,if_neg h,add_zero]
  rw [← balance,Nat.add_sub_cancel]


/-- The disagreement count when each class can be chosen independently. -/
def unrestricted (o : Anchor G) (X : Finset G) (Y : Finset (Finset G)) :=
  (if ∅ ∈ Y then 1 else 0) + ∑ C ∈ shapes o X,
    min (hits Y (group o X C)) ((group o X C).card - hits Y (group o X C))

theorem unrestrictedBound (o : Anchor G) (hd : D ⊆ subsets X) (Y : Finset (Finset G)) :
    unrestricted o X Y ≤ errors X Y D := by
  rw [unrestricted,splitErrors o hd]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro C _
  split
  · exact min_le_right ..
  · exact min_le_left ..

theorem unrestrictedAttained (o : Anchor G) (X : Finset G) (Y : Finset (Finset G)) :
    ∃ D, D ⊆ subsets X ∧ errors X Y D = unrestricted o X Y := by
  obtain ⟨D,hd,he,_⟩ := realize o
    (show positive (shapes o X) (gain o X Y) ⊆ shapes o X from filter_subset _ _)
  refine ⟨D,hd,?_⟩
  rw [splitErrors o hd,he,unrestricted]
  congr 1
  apply sum_congr rfl
  intro C hc
  simp only [positive,mem_filter,hc,true_and,gain]
  split <;> omega

end Grid.Approximation

