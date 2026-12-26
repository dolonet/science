import Grid.LossWindowFailures

/-! The two finite probability bounds for the actual search sample. -/

namespace Grid
open Finset

variable {G : Type} [AddCommGroup G] [DecidableEq G] {X : Finset G}

/-- Union bound on the actual family of bad black masks. -/
theorem badBlack_union_bound (X : Finset G) :
    (∑ A ∈ badBlack X, weight 1 2 (3^X.card) X A) ≤
      ∑ z ∈ deltas X, (2/3:ℚ)^displacementLoss X z := by
  let w := weight 1 2 (3^X.card) X
  have hw : ∀ A, 0 ≤ w A := wt_nonneg (by norm_num) (by norm_num) (by positivity) _
  calc
    _ ≤ ∑ z ∈ deltas X, ∑ A ∈ (X ∩ shift X z).powerset, w A :=
      weighted_union _ _ w hw
    _ = ∑ z ∈ deltas X, (2/3:ℚ)^displacementLoss X z := by
      exact sum_congr rfl fun z _ => black_subset_mass _ _ (inter_subset_left ..)

theorem badBlack_mass_upper (X : Finset G) (o : Anchor G) (ord : LinearOrder G)
    (hadd : letI := ord; ∀ x y v : G, x < y → x+v < y+v)
    {b : ℕ} (hb : BoundaryBound X b) :
    (∑ A ∈ badBlack X, weight 1 2 (3^X.card) X A) ≤
      ((b:ℚ)^2+5*b+12)*(2/3:ℚ)^b :=
  (badBlack_union_bound X).trans (displacement_tail X o ord hadd hb)

theorem badBlack_mass_lower (X : Finset G) (o : Anchor G) (hn : 1 < X.card) :
    (4/3:ℚ)*(2/3:ℚ)^boundary X ≤ (∑ A ∈ badBlack X, weight 1 2 (3^X.card) X A) := by
  obtain ⟨z,hz,hb⟩ := boundary_attaining o hn
  let U := X ∩ shift X z
  let V := X ∩ shift X (-z)
  let w := weight 1 2 (3^X.card) X
  have hu : U ⊆ X := inter_subset_left ..
  have hv : V ⊆ X := inter_subset_left ..
  have hsub : U.powerset ∪ V.powerset ⊆ badBlack X := by
    intro A hA
    rcases mem_union.mp hA with hA | hA
    · exact mem_badBlack.mpr ⟨z,hz,mem_powerset.mp hA⟩
    · exact mem_badBlack.mpr ⟨-z,deltas_neg hz,mem_powerset.mp hA⟩
  have hw : ∀ A, 0 ≤ w A := wt_nonneg (by norm_num) (by norm_num) (by positivity) _
  have he : U.powerset ∩ V.powerset = (U ∩ V).powerset := by
    ext A
    simp [subset_inter_iff]
  have hsum := sum_union_inter (s₁:=U.powerset) (s₂:=V.powerset) (f:=w)
  have hc : V.card = U.card := overlap_neg X z
  change X.card-U.card = boundary X at hb
  have hUV := opposite_overlap_card o hz
  change (U ∩ V).card < U.card at hUV
  have hcard := card_le_card hu
  have hle : boundary X+1 ≤ X.card-(U ∩ V).card := by omega
  have hinter := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 2/3) (by norm_num) hle
  dsimp only [w] at hsum
  rw [he,black_subset_mass X (U ∩ V) ((inter_subset_left ..).trans hu),
    black_subset_mass X U hu,black_subset_mass X V hv,hc,hb] at hsum
  rw [pow_succ] at hinter
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=w) hsub (fun A _ _ => hw A))
  linarith only [hsum,hinter]

/-- The normalized failure count is bounded below by the exact single-position
failure mass and above by that mass plus the entire multiple-position sample. -/
theorem lossWindow_failures_split (X : Finset G) (o : Anchor G) (hn : 1 < X.card) :
    let M := (∑ A ∈ badBlack X, weight 1 2 (3^X.card) X A) - (1/3:ℚ)^X.card
    M ≤ ((searches X \ good X).card:ℚ)/3^X.card ∧
      ((searches X \ good X).card:ℚ)/3^X.card ≤ M +
        ∑ T ∈ (shapes o X).erase (o.norm {0}), ((byStart X T).card:ℚ)/3^X.card := by
  let C := byStart X (o.norm {0})
  let S := searches X
  let D := good X
  have hX : X.Nonempty := card_pos.mp (by omega)
  have hshape := Estimates.single_shift_shape o hX
  have hCS : C ⊆ S := by
    intro f hf
    rw [show S = searches X from rfl, start_union o]
    exact mem_biUnion.mpr ⟨_,hshape,hf⟩
  have hsub : C \ D ⊆ S \ D :=
    fun f hf => mem_sdiff.mpr ⟨hCS (mem_sdiff.mp hf).1,(mem_sdiff.mp hf).2⟩
  have hdecomp : S \ D ⊆ (C \ D) ∪ (S \ C) := by
    intro f hf
    obtain ⟨hs,hd⟩ := mem_sdiff.mp hf
    by_cases hc : f ∈ C
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hc,hd⟩))
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hs,hc⟩))
  have h₁ : ((C \ D).card:ℚ) ≤ ((S \ D).card:ℚ) := by exact_mod_cast card_le_card hsub
  have h₂ : ((S \ D).card:ℚ) ≤ ((C \ D).card:ℚ) + ((S \ C).card:ℚ) := by
    exact_mod_cast (card_le_card hdecomp).trans (card_union_le _ _)
  have h₃ : ((S \ C).card:ℚ) + (C.card:ℚ) = (S.card:ℚ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hCS
  have hc : (C.card:ℚ)/3^X.card = 1-(1/3:ℚ)^X.card := by
    change ((byStart X (o.norm {0})).card:ℚ)/3^X.card = _
    rw [lossWindow_single_start_card X o hX, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by positivity)),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_div, div_self (by positivity), one_div_pow]
  have hl := single_failure_mass o hn
  change ((C \ D).card:ℚ)/3^X.card =
    (∑ A ∈ badBlack X, weight 1 2 (3^X.card) X A) - (1/3:ℚ)^X.card at hl
  have hs := lossWindow_searches_split X o hX
  change (S.card:ℚ)/3^X.card = _ at hs
  have h₁' := div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ (3:ℚ)^X.card)
  have h₂' := div_le_div_of_nonneg_right h₂ (by positivity : 0 ≤ (3:ℚ)^X.card)
  rw [add_div] at h₂'
  have h₃' := congrArg (· / (3:ℚ)^X.card) h₃
  dsimp only at h₃'
  rw [add_div] at h₃'
  dsimp only
  constructor
  · rw [← hl]
    exact h₁'
  · rw [← hl]
    linarith only [h₂',h₃',hc,hs]

/-- Number of searches failing the dictionary criterion, normalized by 3^n. -/
theorem lossWindow_failures_unnormalized (X : Finset G) (o : Anchor G) (ord : LinearOrder G)
    (hadd : letI := ord; ∀ x y v : G, x < y → x+v < y+v) (hn : 1 < X.card) :
    let b := boundary X
    (4/3:ℚ)*(2/3:ℚ)^b - (1/3:ℚ)^X.card ≤ ((searches X \ good X).card:ℚ)/3^X.card ∧
      ((searches X \ good X).card:ℚ)/3^X.card ≤ ((b:ℚ)^2+5*b+16)*(2/3:ℚ)^b := by
  obtain ⟨hl,hu⟩ := lossWindow_failures_split X o hn
  have hb := (attained hn).1
  have hm := badBlack_mass_upper X o ord hadd hb
  have hs := lossWindow_multiple_start_mass_lt X o ord hadd hb
  dsimp only
  constructor
  · linarith only [badBlack_mass_lower X o hn,hl]
  · have hr : ((boundary X:ℚ)^2+5*boundary X+16)*(2/3:ℚ)^boundary X =
        ((boundary X:ℚ)^2+5*boundary X+12)*(2/3:ℚ)^boundary X+4*(2/3:ℚ)^boundary X := by
      ring
    rw [hr]
    linarith only [hu,hm,hs,pow_nonneg (by norm_num : (0:ℚ) ≤ 1/3) X.card]

/-- The exponentially small correction caused by the excluded all-free label. -/
theorem lossWindow_empty_correction (X : Finset G) (o : Anchor G) (hn : 1 < X.card) :
    (1/3:ℚ)^X.card ≤ (2/3:ℚ)^boundary X / 6 := by
  obtain ⟨hb,hb'⟩ := boundary_pos_lt o hn
  have hm : boundary X+1 ≤ X.card := hb'
  calc
    _ ≤ (1/3:ℚ)^(boundary X+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    _ = (1/3:ℚ)*(1/3:ℚ)^boundary X := pow_succ' _ _
    _ ≤ (1/3:ℚ)*((2/3:ℚ)^boundary X / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [le_div_iff (by norm_num), div_pow, one_pow, mul_comm _ (2:ℚ), mul_one_div, div_pow,
        div_le_div_right (by positivity)]
      simpa only [pow_one] using (pow_le_pow_right (by norm_num : (1:ℚ) ≤ 2) hb)
    _ = _ := by ring

/-- Convert the failure from its search probability to its count normalized
by 3^n, keeping the exact search normalization. -/
theorem lossWindow_failure_ratio (X : Finset G) (o : Anchor G) (hn : 1 < X.card) :
    1-(good X).card/(searches X).card =
      (((searches X \ good X).card:ℚ)/3^X.card)/(((searches X).card:ℚ)/3^X.card) := by
  have hS : (0:ℚ) < (searches X).card := by
    exact_mod_cast lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 3)) (lossWindow_searches_lower X o hn)
  have hi : good X ⊆ searches X := fun f hf => mem_searches.mpr (mem_good.mp hf).1
  rw [card_sdiff hi,Nat.cast_sub (card_le_card hi),div_div_div_cancel_right _ (by positivity),
    sub_div,div_self hS.ne']

/-- Since there are at least 3^n searches, the normalization by 3^n gives an
upper bound on the actual failure probability. -/
theorem lossWindow_probability_le_normalized (X : Finset G) (o : Anchor G) (hn : 1 < X.card) :
    1-(good X).card/(searches X).card ≤ ((searches X \ good X).card:ℚ)/3^X.card := by
  rw [lossWindow_failure_ratio X o hn]
  apply div_le_self (by positivity)
  rw [le_div_iff (by positivity),one_mul]
  exact_mod_cast lossWindow_searches_lower X o hn

/-- The probability union bound retaining the actual overlap losses. -/
theorem lossWindow_union_bound (X : Finset G) (o : Anchor G) (ord : LinearOrder G)
    (hadd : letI := ord; ∀ x y v : G, x < y → x+v < y+v) (hn : 1 < X.card) :
    1-(good X).card/(searches X).card ≤ (∑ z ∈ deltas X, (2/3:ℚ)^displacementLoss X z)
      + 4*(2/3:ℚ)^boundary X := by
  apply (lossWindow_probability_le_normalized X o hn).trans
  obtain ⟨_,h⟩ := lossWindow_failures_split X o hn
  have hm := lossWindow_multiple_start_mass_lt X o ord hadd (attained hn).1
  linarith only [h,hm,badBlack_union_bound X,pow_nonneg (by norm_num : (0:ℚ) ≤ 1/3) X.card]

/-- The finite inequalities of the loss-under-translation theorem for the
actual dictionary and search counts. -/
theorem lossWindow_probability (X : Finset G) (o : Anchor G) (ord : LinearOrder G)
    (hadd : letI := ord; ∀ x y v : G, x < y → x+v < y+v) (hn : 1 < X.card) :
    let b := boundary X
    ((4/3:ℚ)*(2/3:ℚ)^b-(1/3:ℚ)^X.card)/(1+4*(2/3:ℚ)^b) ≤
      1-(good X).card/(searches X).card ∧
      1-(good X).card/(searches X).card ≤ ((b:ℚ)^2+5*b+16)*(2/3:ℚ)^b := by
  let b := boundary X
  let S := ((searches X).card:ℚ)/3^X.card
  let L := (4/3:ℚ)*(2/3:ℚ)^b-(1/3:ℚ)^X.card
  let U := 1+4*(2/3:ℚ)^b
  have hX : X.Nonempty := card_pos.mp (by omega)
  have hS : 1 ≤ S := by
    rw [le_div_iff (by positivity),one_mul]
    exact_mod_cast lossWindow_searches_lower X o hn
  have hs : S ≤ U := (lossWindow_searches_upper X o ord hadd hX (attained hn).1).le
  have hpos : 0 < S := lt_of_lt_of_le (by norm_num) hS
  have hl : 0 ≤ L := by
    dsimp only [L,b]
    linarith only [lossWindow_empty_correction X o hn, pow_nonneg (by norm_num : (0:ℚ) ≤ 2/3)
      (boundary X)]
  obtain ⟨hfl,hfu⟩ := lossWindow_failures_unnormalized X o ord hadd hn
  change L/U ≤ 1-(good X).card/(searches X).card ∧
    1-(good X).card/(searches X).card ≤ ((b:ℚ)^2+5*b+16)*(2/3:ℚ)^b
  constructor
  · rw [lossWindow_failure_ratio X o hn]
    exact (div_le_div_of_nonneg_left hl hpos hs).trans (div_le_div_of_nonneg_right hfl hpos.le)
  · exact (lossWindow_probability_le_normalized X o hn).trans hfu

end Grid
