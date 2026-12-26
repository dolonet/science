import Grid.LossWindowLine

/-! The contribution of multiple positions in the lower-sharpness windows. -/

namespace Grid.LossWindowLine
open Finset

private def span (T : Finset ℤ) : ℕ := if h : T.Nonempty then (T.max' h).toNat else 0

private theorem span_data {X T : Finset ℤ} (hT : T ∈ shapes SharpLine.anchor X) :
    (0:ℤ) ∈ T ∧ (span T:ℤ) ∈ T ∧ T ⊆ interval 0 (span T) := by
  obtain ⟨hne,hzero,_⟩ := mem_shapes.mp hT
  have he : T.min' hne = 0 := by simpa [SharpLine.anchor,hne] using hzero
  have hz : (0:ℤ) ∈ T := he ▸ min'_mem T hne
  have hmax : 0 ≤ T.max' hne := le_max' T _ hz
  have hspan : (span T:ℤ) = T.max' hne := by
    rw [span,dif_pos hne,Int.toNat_of_nonneg hmax]
  refine ⟨hz,hspan.symm ▸ max'_mem T hne,?_⟩
  intro t ht
  exact mem_interval.mpr ⟨he ▸ min'_le T t ht,hspan.symm ▸ le_max' T t ht⟩

private theorem span_pos {X T : Finset ℤ}
    (hT : T ∈ (shapes SharpLine.anchor X).erase (SharpLine.anchor.norm {0})) :
    0 < span T := by
  obtain ⟨hne,hs⟩ := mem_erase.mp hT
  obtain ⟨hz,_,hsub⟩ := span_data hs
  have hs₀ : SharpLine.anchor.norm ({0} : Finset ℤ) = {0} := by
    simp [Anchor.norm,SharpLine.anchor]
  by_contra hn
  apply hne
  rw [hs₀]
  apply Subset.antisymm _ (singleton_subset_iff.mpr hz)
  intro x hx
  have h := mem_interval.mp (hsub hx)
  rw [mem_singleton]
  omega

private theorem fits_le_span_overlap {X T : Finset ℤ}
    (hT : T ∈ shapes SharpLine.anchor X) :
    (fits X T).card ≤ overlap X (span T:ℤ) := by
  obtain ⟨hz,hspan,_⟩ := span_data hT
  have hp : ({0, (span T:ℤ)} : Finset ℤ) ⊆ T :=
    insert_subset_iff.mpr ⟨hz,singleton_subset_iff.mpr hspan⟩
  have hs : fits X T ⊆ fits X ({0,(span T:ℤ)} : Finset ℤ) := by
    intro x hx
    exact (fits_iff (insert_nonempty _ _)).mpr ((shift_subset hp x).trans
      ((fits_iff (mem_shapes.mp hT).1).mp hx))
  rw [fits_zero_pair] at hs
  exact (card_le_card hs).trans (overlap_neg X _).le

private theorem short_span_loss {m : ℕ} (hm : 4 ≤ m) {T : Finset ℤ}
    (ht : T ∈ (shapes SharpLine.anchor (window m)).erase (SharpLine.anchor.norm {0}))
    (hsmall : span T < m) : m+span T-1 ≤ windowLoss (window m) T := by
  have hc := window_card (show 0 < m by omega)
  have hp := span_pos ht
  have hfits := fits_le_span_overlap (mem_erase.mp ht).2
  have hshort : overlap (window m) (span T:ℤ) = m-span T := by
    rw [overlap,short_overlap (by omega) (by exact_mod_cast hp) (by exact_mod_cast hsmall),card_interval]
    have h := Int.toNat_of_nonneg (show (0:ℤ) ≤ (m:ℤ)-1-(span T:ℤ)+1 by omega)
    omega
  change _ ≤ (window m).card - (fits (window m) T).card
  rw [hshort] at hfits
  omega

private theorem long_span_loss {m : ℕ} (hm : 4 ≤ m) {T : Finset ℤ}
    (ht : T ∈ shapes SharpLine.anchor (window m))
    (hlarge : m ≤ span T) : (window m).card-2 ≤ windowLoss (window m) T := by
  have hfits := (fits_le_span_overlap ht).trans (long_overlap (show 0 < m by omega)
    (by exact_mod_cast hlarge))
  exact Nat.sub_le_sub_left hfits _

/-- The contribution below span m is O(3^-m); at span at least m, each
shape fits at most twice and the general window tail applies. -/
theorem multiple_mass {m : ℕ} (hm : 4 ≤ m) :
    let X := window m
    (∑ T ∈ (shapes SharpLine.anchor X).erase (SharpLine.anchor.norm {0}),
      ((byStart X T).card:ℚ)/3^X.card) ≤
      12*(1/3:ℚ)^m + 4*(2/3:ℚ)^(X.card-2) := by
  intro X
  let S := (shapes SharpLine.anchor X).erase (SharpLine.anchor.norm {0})
  let N := S.filter (fun T => span T < m)
  let H := S.filter (fun T => ¬ span T < m)
  let w := fun T => ((byStart X T).card:ℚ)/3^X.card
  have hS : S ⊆ shapes SharpLine.anchor X := erase_subset _ _
  have hlarge : (∑ T ∈ H,w T) ≤ 4*(2/3:ℚ)^(X.card-2) := by
    refine (lossWindow_start_mass_lt X SharpLine.anchor inferInstance
      (fun _ _ _ h => add_lt_add_right h _) H ((filter_subset _ _).trans hS) (X.card-2)
      (fun T ht => long_span_loss hm (hS (mem_filter.mp ht).1)
        (le_of_not_gt (mem_filter.mp ht).2))).le
  have hsmall : (∑ T ∈ N,w T) ≤ 12*(1/3:ℚ)^m := by
    have hmap : ∀ T ∈ N, span T-1 ∈ range (m-1) := by
      intro T hT
      obtain ⟨hS',hN⟩ := mem_filter.mp hT
      have hp := span_pos hS'
      exact mem_range.mpr (by omega)
    have hbin (j : ℕ) :
        (∑ T ∈ N.filter (fun T => span T-1 = j),w T) ≤
          4*(1/3:ℚ)^m*(2/3:ℚ)^j := by
      let F := N.filter (fun T => span T-1 = j)
      have hdata (T : Finset ℤ) (hT : T ∈ F) : T ∈ S ∧ span T < m ∧ span T = j+1 := by
        obtain ⟨hN,hj⟩ := mem_filter.mp hT
        obtain ⟨hS',hN'⟩ := mem_filter.mp hN
        have hp := span_pos hS'
        exact ⟨hS',hN',by omega⟩
      have hsub : F ⊆ (interval 0 (j+1)).powerset := by
        intro T hT
        have h := hdata T hT
        have hs := (span_data (hS h.1)).2.2
        rw [h.2.2,Nat.cast_add,Nat.cast_one] at hs
        exact mem_powerset.mpr hs
      have hc : F.card ≤ 2^(j+2) := by
        refine (card_le_card hsub).trans_eq ?_
        rw [card_powerset,card_interval]
        rw [show (j:ℤ)+1-0+1 = ((j+2:ℕ):ℤ) from by push_cast; ring,Int.toNat_natCast]
      have hterm : ∀ T ∈ F, w T ≤ (1/3:ℚ)^(m+j) := by
        intro T hT
        have h := hdata T hT
        have hLoss := short_span_loss hm h.1 h.2.1
        change m+span T-1 ≤ windowLoss X T at hLoss
        rw [h.2.2] at hLoss
        exact (lossWindow_start_weight_lt (hS h.1)).le.trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show m+j ≤ windowLoss X T by
            omega))
      change ∑ T ∈ F,w T ≤ _
      calc
        _ ≤ F.card • ((1/3:ℚ)^(m+j)) := sum_le_card_nsmul _ _ _ hterm
        _ = (F.card:ℚ)*(1/3:ℚ)^(m+j) := nsmul_eq_mul _ _
        _ ≤ (2:ℚ)^(j+2)*(1/3:ℚ)^(m+j) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
        _ = _ := by
          rw [pow_add (2:ℚ),pow_add (1/3:ℚ)]
          calc
            _ = 4*(1/3:ℚ)^m*((2:ℚ)^j*(1/3:ℚ)^j) := by ring
            _ = _ := by rw [← mul_pow]; norm_num
    rw [← sum_fiberwise_of_maps_to hmap w]
    calc
      _ ≤ ∑ j ∈ range (m-1),4*(1/3:ℚ)^m*(2/3:ℚ)^j :=
        sum_le_sum (fun j _ => hbin j)
      _ ≤ _ := by
        rw [← mul_sum]
        have hh := mul_le_mul_of_nonneg_left (Estimates.layers_le (m-1))
          (by positivity : 0 ≤ 4*(1/3:ℚ)^m)
        change 4*(1/3:ℚ)^m*(∑ j ∈ range (m-1),(2/3:ℚ)^j) ≤ 4*(1/3:ℚ)^m*3 at hh
        linarith only [hh]
  change ∑ T ∈ S,w T ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun T => span T < m) w]
  exact add_le_add hsmall hlarge

end Grid.LossWindowLine
