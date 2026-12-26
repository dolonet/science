import Grid.LossWindowLine

/-! Black-mask mass for the lower-sharpness windows. -/

namespace Grid.LossWindowLine
open Finset

private def lowerEnd (m : ℕ) := interval 0 ((m:ℤ)-2)
private def upperEnd (m : ℕ) := interval 1 ((m:ℤ)-1)

private theorem lowerEnd_subset (m : ℕ) : lowerEnd m ⊆ window m := by
  intro a ha
  have hh := mem_interval.mp ha
  exact mem_union.mpr (Or.inl (mem_core.mpr ⟨by omega,by omega⟩))

private theorem upperEnd_subset (m : ℕ) : upperEnd m ⊆ window m := by
  intro a ha
  have hh := mem_interval.mp ha
  exact mem_union.mpr (Or.inl (mem_core.mpr ⟨by omega,by omega⟩))

private theorem ends_inter (m : ℕ) : upperEnd m ∩ lowerEnd m = interval 1 ((m:ℤ)-2) := by
  ext a
  simp only [upperEnd,lowerEnd,mem_inter,mem_interval]
  omega

private theorem overlap_cover_ends {m : ℕ} (hm : 4 ≤ m) {z : ℤ} (hz : z ≠ 0)
    (h : |z| < m) :
    window m ∩ shift (window m) z ⊆ upperEnd m ∨
      window m ∩ shift (window m) z ⊆ lowerEnd m := by
  rcases lt_or_gt_of_ne hz with hn | hp
  · right
    rw [abs_of_neg hn] at h
    rw [show z = -(-z) from (neg_neg _).symm,short_overlap_neg (by omega) (by omega) h]
    intro a ha
    apply mem_interval.mpr
    have hh := mem_interval.mp ha
    omega
  · left
    rw [abs_of_nonneg hp.le] at h
    rw [short_overlap (by omega) hp h]
    intro a ha
    apply mem_interval.mpr
    have hh := mem_interval.mp ha
    omega

private theorem overlap_long_abs {m : ℕ} (hm : 0 < m) {z : ℤ} (hz : (m:ℤ) ≤ |z|) :
    overlap (window m) z ≤ 2 := by
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h] at hz
    exact long_overlap hm hz
  · rw [abs_of_neg h] at hz
    simpa only [overlap_neg] using long_overlap hm hz

private theorem ends_mass {m : ℕ} (hm : 4 ≤ m) :
    (∑ A ∈ (upperEnd m).powerset ∪ (lowerEnd m).powerset,
      weight 1 2 (3^(window m).card) (window m) A) =
      (4/3:ℚ)*(2/3:ℚ)^m := by
  let X := window m
  let U := upperEnd m
  let V := lowerEnd m
  let w := weight 1 2 (3^X.card) X
  have hU : U ⊆ X := upperEnd_subset m
  have hV : V ⊆ X := lowerEnd_subset m
  have hi : U.powerset ∩ V.powerset = (U ∩ V).powerset := by
    ext A
    simp [subset_inter_iff]
  have hX : X.card = 2*m-1 := window_card (by omega)
  have hcU : U.card = m-1 := by
    change (interval 1 ((m:ℤ)-1)).card = _
    rw [card_interval]
    have h := Int.toNat_of_nonneg (show (0:ℤ) ≤ (m:ℤ)-1-1+1 by omega)
    omega
  have hcV : V.card = m-1 := by
    change (interval 0 ((m:ℤ)-2)).card = _
    rw [card_interval]
    have h := Int.toNat_of_nonneg (show (0:ℤ) ≤ (m:ℤ)-2-0+1 by omega)
    omega
  have hcI : (U ∩ V).card = m-2 := by
    change (upperEnd m ∩ lowerEnd m).card = _
    rw [ends_inter,card_interval]
    have h := Int.toNat_of_nonneg (show (0:ℤ) ≤ (m:ℤ)-2-1+1 by omega)
    omega
  have hlU : X.card-U.card = m := by omega
  have hlV : X.card-V.card = m := by omega
  have hlI : X.card-(U ∩ V).card = m+1 := by omega
  have hs := sum_union_inter (s₁:=U.powerset) (s₂:=V.powerset) (f:=w)
  dsimp only [w] at hs
  rw [hi,black_subset_mass X (U ∩ V) ((inter_subset_left ..).trans hU),
    black_subset_mass X U hU,black_subset_mass X V hV,hlU,hlV,hlI,pow_succ] at hs
  change (∑ A ∈ U.powerset ∪ V.powerset, weight 1 2 (3^X.card) X A) =
      (4/3:ℚ)*(2/3:ℚ)^m
  linarith only [hs]

/-- The two overlaps at ±1 give the complete mass from short shifts.
The remaining shifts contribute at most n² times the mass of a two-cell
overlap. -/
theorem badBlack_mass {m : ℕ} (hm : 4 ≤ m) :
    let X := window m
    (∑ A ∈ badBlack X, weight 1 2 (3^X.card) X A) ≤
      (4/3:ℚ)*(2/3:ℚ)^m+(X.card:ℚ)^2*(2/3:ℚ)^(X.card-2) := by
  intro X
  let U := (upperEnd m).powerset ∪ (lowerEnd m).powerset
  let D := (deltas X).filter (fun z => (m:ℤ) ≤ |z|)
  let V := D.biUnion (fun z => (X ∩ shift X z).powerset)
  let w := weight 1 2 (3^X.card) X
  have hw : ∀ A, 0 ≤ w A := wt_nonneg (by norm_num) (by norm_num) (by positivity) _
  have hs : badBlack X ⊆ U ∪ V := by
    intro A hA
    obtain ⟨z,hz,hsub⟩ := mem_badBlack.mp hA
    by_cases h : |z| < m
    · have hne := (mem_deltas.mp hz).1
      rcases overlap_cover_ends hm hne h with hl | hr
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_powerset.mpr (hsub.trans hl)))))
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_powerset.mpr (hsub.trans hr)))))
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr
        ⟨z,mem_filter.mpr ⟨hz,le_of_not_gt h⟩,mem_powerset.mpr hsub⟩))
  have hcard : D.card ≤ X.card^2 := by
    refine (card_filter_le _ _).trans (card_erase_le.trans ?_)
    exact card_image_le.trans (by rw [card_product,pow_two])
  have hV : (∑ A ∈ V,w A) ≤ (X.card:ℚ)^2*(2/3:ℚ)^(X.card-2) := by
    apply (weighted_union _ _ w hw).trans
    calc
      _ ≤ ∑ _z ∈ D, (2/3:ℚ)^(X.card-2) := by
        apply sum_le_sum
        intro z hz
        have h := overlap_long_abs (show 0 < m by omega) (mem_filter.mp hz).2
        rw [black_subset_mass X (X ∩ shift X z) (inter_subset_left ..)]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_left h _)
      _ = (D.card:ℚ)*(2/3:ℚ)^(X.card-2) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hU : (∑ A ∈ U,w A) = (4/3:ℚ)*(2/3:ℚ)^m := ends_mass hm
  have hUV := sum_union_inter (s₁:=U) (s₂:=V) (f:=w)
  have hi : 0 ≤ ∑ A ∈ U ∩ V,w A := sum_nonneg (fun A _ => hw A)
  apply (sum_le_sum_of_subset_of_nonneg (f:=w) hs (fun A _ _ => hw A)).trans
  linarith only [hUV,hi,hU,hV]

end Grid.LossWindowLine
