import Grid.LossWindow
import Grid.EstimatesSampleCounts

/-! Apply the loss tail to actual search counts. -/

namespace Grid
open Finset

variable {G : Type} [AddCommGroup G] [DecidableEq G] {X T : Finset G} {o : Anchor G}

/-- A fixed element of T embeds its set of admissible translations into X. -/
theorem fits_card_le_window (hT : T.Nonempty) : (fits X T).card ≤ X.card := by
  obtain ⟨u,hu⟩ := hT
  have hsub := (dual_fits ⟨u,hu⟩).mp (Subset.rfl : fits X T ⊆ fits X T) u hu
  simpa only [shift_card] using card_le_card hsub

/-- Count a single shape after removing the all-free labelling. -/
theorem lossWindow_start_weight_lt (hT : T ∈ shapes o X) :
    ((byStart X T).card:ℚ)/3^X.card < (1/3:ℚ)^windowLoss X T := by
  have hpow : 1 ≤ (3:ℕ)^(fits X T).card := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hc := fits_card_le_window (X:=X) (mem_shapes.mp hT).1
  rw [card_byStart hT, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    windowLoss, one_div_pow, lt_div_iff (by positivity), div_mul_eq_mul_div,
    div_lt_iff (by positivity), sub_mul, ← pow_add, Nat.add_sub_of_le hc]
  have hpos : 0 < (3:ℚ)^(X.card-(fits X T).card) := by positivity
  nlinarith only [hpos]

/-- Every shape has one excluded labelling, so the count tail is strict,
including when the specified family of shapes is empty. -/
theorem lossWindow_start_mass_lt (X : Finset G) (o : Anchor G) (ord : LinearOrder G)
    (hadd : letI := ord; ∀ x y v : G, x < y → x+v < y+v)
    (S : Finset (Finset G)) (hS : S ⊆ shapes o X) (m : ℕ)
    (hm : ∀ T ∈ S, m ≤ X.card - (fits X T).card) :
    (∑ T ∈ S, ((byStart X T).card:ℚ)/3^X.card) < 4*(2/3:ℚ)^m := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨T,hT⟩
  · rw [sum_empty]
    positivity
  apply lt_of_lt_of_le _ (lossWindow_tail X o ord hadd S hS m hm)
  exact sum_lt_sum (fun U hU => (lossWindow_start_weight_lt (hS hU)).le) ⟨T,hT,lossWindow_start_weight_lt (hS hT)⟩

private theorem norm_singleton (hT : T ∈ shapes o X) (hc : T.card = 1) :
    T = o.norm ({0} : Finset G) := by
  obtain ⟨a,rfl⟩ := card_eq_one.mp hc
  have h := o.norm_shift (U:=({0} : Finset G)) (singleton_nonempty 0) a
  rw [show shift ({0} : Finset G) a = {a} from by simp [shift]] at h
  simpa [Anchor.norm, (mem_shapes.mp hT).2.1] using h

/-- There are 3^n-1 searches with exactly one position. -/
theorem lossWindow_single_start_card (X : Finset G) (o : Anchor G) (hn : X.Nonempty) :
    (byStart X (o.norm {0})).card = 3^X.card-1 := by
  rw [card_byStart (Estimates.single_shift_shape o hn), Anchor.norm,
    fits_shift (singleton_nonempty _), shift_card, fits_one, shift_card]

/-- Search count split by the number of allowed positions. -/
theorem lossWindow_searches_split (X : Finset G) (o : Anchor G) (hn : X.Nonempty) :
    ((searches X).card:ℚ)/3^X.card = 1-(1/3:ℚ)^X.card +
      ∑ T ∈ (shapes o X).erase (o.norm {0}), ((byStart X T).card:ℚ)/3^X.card := by
  have ht := Estimates.single_shift_shape o hn
  have hsum : (searches X).card = (byStart X (o.norm {0})).card +
      ∑ T ∈ (shapes o X).erase (o.norm {0}), (byStart X T).card := by
    rw [start_union o, card_biUnion (fun _ hu _ hv => start_disjoint hu hv)]
    exact (add_sum_erase _ _ ht).symm
  have hsingle : ((byStart X (o.norm {0})).card:ℚ)/3^X.card = 1-(1/3:ℚ)^X.card := by
    rw [lossWindow_single_start_card X o hn, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by positivity)),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_div, div_self (by positivity), one_div_pow]
  rw [hsum,Nat.cast_add,Nat.cast_sum,add_div,sum_div,hsingle]

/-- Only the class with one allowed position can have fewer than b lost
cells when every nonzero displacement loses at least b cells. -/
theorem lossWindow_multi_start_loss (X : Finset G) (o : Anchor G) {b : ℕ}
    (hb : BoundaryBound X b) {T : Finset G} (hT : T ∈ (shapes o X).erase (o.norm {0})) :
    b ≤ windowLoss X T := by
  obtain ⟨hne,hshape⟩ := mem_erase.mp hT
  have hc := (mem_shapes.mp hshape).1.card_pos
  have hh : T.card ≠ 1 := fun e => hne (norm_singleton hshape e)
  exact Nat.le_sub_of_add_le (boundary_loss (T:=T) hb (by omega))

theorem lossWindow_multiple_start_mass_lt (X : Finset G) (o : Anchor G) (ord : LinearOrder G)
    (hadd : letI := ord; ∀ x y v : G, x < y → x+v < y+v)
    {b : ℕ} (hb : BoundaryBound X b) :
    (∑ T ∈ (shapes o X).erase (o.norm {0}), ((byStart X T).card:ℚ)/3^X.card) < 4*(2/3:ℚ)^b :=
  lossWindow_start_mass_lt X o ord hadd _ (erase_subset _ _) b
    (fun _ hT => lossWindow_multi_start_loss X o hb hT)

/-- The count of all searches, divided by 3^n, is below 1 + 4 beta^b for any
uniform lower bound b on the loss from a nonzero translation. -/
theorem lossWindow_searches_upper (X : Finset G) (o : Anchor G) (ord : LinearOrder G)
    (hadd : letI := ord; ∀ x y v : G, x < y → x+v < y+v)
    (hn : X.Nonempty) {b : ℕ} (hb : BoundaryBound X b) :
    ((searches X).card:ℚ)/3^X.card < 1+4*(2/3:ℚ)^b := by
  rw [lossWindow_searches_split X o hn]
  linarith only [lossWindow_multiple_start_mass_lt X o ord hadd hb,
    pow_nonneg (by norm_num : (0:ℚ) ≤ 1/3) X.card]

/-- A window with two distinct cells has all 3^n - 1 single-position searches
and at least one search with two positions. -/
theorem lossWindow_searches_lower (X : Finset G) (o : Anchor G) (hn : 1 < X.card) :
    3^X.card ≤ (searches X).card := by
  obtain ⟨a,ha,c,hc,hne⟩ := one_lt_card.mp hn
  let T₀ := o.norm ({0} : Finset G)
  let T₁ := o.norm ({a,c} : Finset G)
  have hT₀ : T₀ ∈ shapes o X := Estimates.single_shift_shape o ⟨a,ha⟩
  have hT₁ : T₁ ∈ shapes o X :=
    mem_image.mpr ⟨_,mem_subsets.mpr ⟨insert_nonempty _ _,
      insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hc⟩⟩,rfl⟩
  have hne' : T₁ ≠ T₀ := by
    intro he
    have he' := congrArg card he
    simp [T₀, T₁, Anchor.norm, card_pair hne] at he'
  have hone : (byStart X T₀).card = 3^X.card - 1 :=
    lossWindow_single_start_card X o ⟨a,ha⟩
  have htwo : 1 ≤ (byStart X T₁).card := by
    rw [card_byStart hT₁]
    have hp := Nat.pow_le_pow_right (by decide : 0 < 3) (mem_shapes.mp hT₁).2.2.card_pos
    omega
  have hs : ({T₀,T₁} : Finset (Finset G)) ⊆ shapes o X :=
    insert_subset_iff.mpr ⟨hT₀,singleton_subset_iff.mpr hT₁⟩
  rw [start_union o, card_biUnion (fun _ hu _ hv => start_disjoint hu hv)]
  have he := sum_le_sum_of_subset_of_nonneg (f := fun T => (byStart X T).card) hs
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (not_mem_singleton.mpr hne'.symm), sum_singleton] at he
  dsimp only at he
  rw [hone] at he
  have hpos : 0 < (3:ℕ)^X.card := by positivity
  exact (show 3^X.card ≤ (3^X.card-1) + (byStart X T₁).card by omega).trans he

end Grid
