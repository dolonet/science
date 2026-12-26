import Grid.LossWindowCounts
import Grid.SharpBoundary

/-! Displacements with small loss and their weighted count. -/

namespace Grid
open Finset

variable {G : Type} [AddCommGroup G] [DecidableEq G] {X : Finset G} {z : G}

/-- Loss from a given nonzero displacement. The existing overlap uses
translations by z and has the same size for either sign of z. -/
def displacementLoss (X : Finset G) (z : G) : ℕ := X.card - overlap X z

theorem mem_deltas : z ∈ deltas X ↔ z ≠ 0 ∧ (X ∩ shift X z).Nonempty := by
  constructor
  · intro h
    obtain ⟨hne,hd⟩ := mem_erase.mp h
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hd
    exact ⟨hne,a,mem_inter.mpr ⟨(mem_product.mp hp).1,mem_shift.mpr
      (by simpa using (mem_product.mp hp).2)⟩⟩
  · rintro ⟨hne,a,ha⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp ha
    exact mem_erase.mpr ⟨hne,mem_image.mpr ⟨(a,a-z),
      mem_product.mpr ⟨ha,mem_shift.mp hb⟩,sub_sub_cancel _ _⟩⟩

theorem shift_overlap_neg (X : Finset G) (z : G) :
    shift (X ∩ shift X z) (-z) = X ∩ shift X (-z) := by
  ext a
  simp [mem_inter, mem_shift, and_comm]

theorem overlap_neg (X : Finset G) (z : G) : overlap X (-z) = overlap X z := by
  rw [overlap, ← shift_overlap_neg, shift_card]
  rfl

theorem deltas_neg (hz : z ∈ deltas X) : -z ∈ deltas X := by
  obtain ⟨hne,h⟩ := mem_deltas.mp hz
  exact mem_deltas.mpr ⟨neg_ne_zero.mpr hne,
    shift_overlap_neg X z ▸ (nonempty_shift.mpr h : (shift (X ∩ shift X z) (-z)).Nonempty)⟩

theorem fits_zero_pair (X : Finset G) (z : G) :
    fits X {0,z} = X ∩ shift X (-z) := by
  ext a
  rw [fits_iff (insert_nonempty _ _), mem_inter, mem_shift, sub_neg_eq_add]
  simp [shift, insert_subset_iff, add_comm]

theorem overlap_lt (o : Anchor G) (hn : X.Nonempty) (hz : z ≠ 0) :
    overlap X z < X.card := by
  have hc : overlap X z ≤ X.card := card_le_card (inter_subset_left ..)
  apply lt_of_le_of_ne hc
  intro he
  have h₁ : X ∩ shift X z = X := eq_of_subset_of_card_le (inter_subset_left ..) he.ge
  have h₂ : X ∩ shift X z = shift X z :=
    eq_of_subset_of_card_le (inter_subset_right ..) (by simpa only [shift_card, overlap] using he.ge)
  apply hz
  exact o.free hn (show shift X z = shift X 0 from by simpa only [shift_zero] using h₂.symm.trans h₁)

theorem boundary_pos_lt (o : Anchor G) (hn : 1 < X.card) :
    0 < boundary X ∧ boundary X < X.card := by
  obtain ⟨hb,z,hne,he⟩ := attained hn
  have hlt := overlap_lt (X:=X) o (card_pos.mp (lt_trans (by decide : 0 < 1) hn)) hne
  obtain ⟨a,ha,c,hc,hne'⟩ := one_lt_card.mp hn
  have hd : a-c ∈ deltas X :=
    mem_erase.mpr ⟨sub_ne_zero.mpr hne',mem_image.mpr
      ⟨(a,c),mem_product.mpr ⟨ha,hc⟩,rfl⟩⟩
  have hh := hb (a-c) (sub_ne_zero.mpr hne')
  change boundary X + overlap X (a-c) ≤ X.card at hh
  have hp := (mem_deltas.mp hd).2.card_pos
  change 0 < overlap X (a-c) at hp
  constructor <;> omega

/-- An attaining displacement has nonempty overlap, as does its negative. -/
theorem boundary_attaining (o : Anchor G) (hn : 1 < X.card) :
    ∃ z ∈ deltas X, displacementLoss X z = boundary X := by
  obtain ⟨_,z,hz,he⟩ := attained hn
  have hp := (boundary_pos_lt o hn).2
  exact ⟨z,mem_deltas.mpr ⟨hz,card_pos.mp (show 0 < overlap X z by omega)⟩,
    by unfold displacementLoss; omega⟩

/-- Overlap with an attaining displacement and its negative has at least one
fewer cell than either overlap. -/
theorem opposite_overlap_card (o : Anchor G) (hz : z ∈ deltas X) :
    ((X ∩ shift X z) ∩ (X ∩ shift X (-z))).card < overlap X z := by
  let U := X ∩ shift X z
  let V := X ∩ shift X (-z)
  have he : shift U (-z) = V := shift_overlap_neg X z
  have hc : V.card = U.card := overlap_neg X z
  have hne : U ≠ V := by
    intro h
    have hh := o.free (mem_deltas.mp hz).2
      (show shift U (-z) = shift U 0 from by rw [he,shift_zero,h])
    exact (mem_deltas.mp hz).1 (neg_eq_zero.mp hh)
  change (U ∩ V).card < U.card
  apply lt_of_le_of_ne (card_le_card (inter_subset_left ..))
  intro hcard
  have hu : U ∩ V = U := eq_of_subset_of_card_le (inter_subset_left ..) hcard.ge
  have hv : U ∩ V = V := eq_of_subset_of_card_le (inter_subset_right ..) (by rw [hc]; exact hcard.ge)
  exact hne (hu.symm.trans hv)

private theorem norm_positive_pair_inj (o : Anchor G) (ord : LinearOrder G)
    (hadd : letI := ord; ∀ x y v : G, x < y → x+v < y+v) {a b : G}
    (ha : letI := ord; 0 < a) (hb : letI := ord; 0 < b)
    (he : o.norm {0,a} = o.norm {0,b}) : a = b := by
  letI := ord
  obtain ⟨v,hv⟩ := (o.same (insert_nonempty _ _)).mp he
  have h₀ : v = 0 ∨ v = b := by
    have hh := shifted (show 0 ∈ ({0,a} : Finset G) by simp) v
    simpa [hv] using hh
  have h₁ : a+v = 0 ∨ a+v = b := by
    have hh := shifted (show a ∈ ({0,a} : Finset G) by simp) v
    simpa [hv] using hh
  rcases h₀ with hv₀ | hvb
  · subst v
    simp only [add_zero] at h₁
    exact h₁.resolve_left ha.ne'
  · subst v
    have hh : b < a+b := by simpa using hadd 0 a b ha
    exact False.elim (hh.ne' (h₁.resolve_left (lt_trans hb hh).ne'))

/-- At most k(k+1) nonzero displacements lose at most k cells. -/
theorem displacement_prefix (X : Finset G) (o : Anchor G) (ord : LinearOrder G)
    (hadd : letI := ord; ∀ x y v : G, x < y → x+v < y+v) (k : ℕ) :
    ((deltas X).filter (fun z => displacementLoss X z ≤ k)).card ≤ k*(k+1) := by
  letI := ord
  classical
  let D := (deltas X).filter (fun z => displacementLoss X z ≤ k)
  let P := D.filter (fun z => 0 < z)
  let A := (shapes o X).filter (fun T => T.card = 2)
  have ha : A ⊆ shapes o X := filter_subset _ _
  have hp : P.card ≤ (A.filter (fun T => windowLoss X T ≤ k)).card := by
    refine card_le_card_of_inj_on (fun z => o.norm {0,z}) ?_ ?_
    · intro z hz
      have hd := (mem_filter.mp (mem_filter.mp hz).1).1
      have hl := (mem_filter.mp (mem_filter.mp hz).1).2
      have h := mem_deltas.mp hd
      have hne : ({0,z} : Finset G).Nonempty := insert_nonempty _ _
      have hh : (fits X ({0,z} : Finset G)).Nonempty := by
        rw [fits_zero_pair]
        exact (mem_deltas.mp (deltas_neg hd)).2
      have hs : o.norm ({0,z} : Finset G) ∈ shapes o X := by
        apply mem_shapes.mpr
        exact ⟨nonempty_shift.mpr hne, o.loc_norm hne, by
          rw [Anchor.norm, fits_shift hne]
          exact nonempty_shift.mpr hh⟩
      apply mem_filter.mpr
      constructor
      · apply mem_filter.mpr
        refine ⟨hs,?_⟩
        change (o.norm ({0,z} : Finset G)).card = 2
        rw [Anchor.norm,shift_card,card_pair h.1.symm]
      · change windowLoss X (o.norm {0,z}) ≤ k
        rw [windowLoss, Anchor.norm, fits_shift hne, shift_card, fits_zero_pair]
        change X.card - overlap X (-z) ≤ k
        simpa [overlap_neg, displacementLoss] using hl
    · intro a ha b hb he
      exact norm_positive_pair_inj o ord hadd (mem_filter.mp ha).2 (mem_filter.mp hb).2 he
  have hneg : D ⊆ P ∪ P.image (fun z => -z) := by
    intro z hz
    obtain ⟨hd,hk⟩ := mem_filter.mp hz
    obtain ⟨hne,_⟩ := mem_deltas.mp hd
    rcases lt_or_gt_of_ne hne with hn | hp'
    · apply mem_union.mpr
      right
      have hpos : 0 < -z := by simpa using hadd z 0 (-z) hn
      have hl : displacementLoss X (-z) ≤ k := by simpa [displacementLoss,overlap_neg] using hk
      exact mem_image.mpr ⟨-z,mem_filter.mpr ⟨mem_filter.mpr ⟨deltas_neg hd,hl⟩,hpos⟩,
        neg_neg z⟩
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hz,hp'⟩))
  have hchoose := hp.trans (lossWindow_prefix_card X o ord hadd A ha 2
    (fun T hT => (mem_filter.mp hT).2) k)
  calc
    D.card ≤ (P ∪ P.image (fun z => -z)).card := card_le_card hneg
    _ ≤ P.card+(P.image (fun z => -z)).card := card_union_le _ _
    _ ≤ 2*((k+1).choose 2) := by
      rw [two_mul]
      exact Nat.add_le_add hchoose (card_image_le.trans hchoose)
    _ ≤ k*(k+1) := by simpa [Nat.choose_two_right,mul_comm] using Nat.mul_div_le ((k+1)*k) 2

/-- Sum of the probabilities that no black cell lies outside an overlap. -/
theorem displacement_tail (X : Finset G) (o : Anchor G) (ord : LinearOrder G)
    (hadd : letI := ord; ∀ x y v : G, x < y → x+v < y+v) {b : ℕ}
    (hb : BoundaryBound X b) :
    (∑ z ∈ deltas X, (2/3:ℚ)^displacementLoss X z) ≤
      ((b:ℚ)^2+5*b+12)*(2/3:ℚ)^b := by
  refine finite_tail_bound (deltas X) (displacementLoss X) (x:=2/3)
    (by norm_num) (by norm_num) (max b X.card) b (le_max_left _ _) ?_ ?_
    (fun k => (k:ℚ)*(k+1)) (fun k => ((k:ℚ)^2+5*k+12)*(2/3:ℚ)^k) ?_ ?_ ?_
  · intro z hz
    exact Nat.le_sub_of_add_le (hb z (mem_deltas.mp hz).1)
  · intro z _
    exact (Nat.sub_le _ _).trans (le_max_right _ _)
  · intro k
    dsimp only
    exact_mod_cast displacement_prefix X o ord hadd k
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : 0 ≤ (max b X.card:ℚ) := by positivity
    push_cast
    nlinarith only [this]
  · intro k
    dsimp only
    push_cast
    rw [pow_succ]
    ring_nf
    exact le_rfl

end Grid
