import Grid.EstimatesGrowing

/-!
# Appendix C.1. A lower bound on the transverse search remainder

Use two distinct slices of a nontrivial transverse coordinate. Each has
at least N cells. Every union of one nonempty subset of each slice has a
normalized shape with positive transverse diameter. Its location is one
of the placements counted in the dual formula.
-/

namespace Grid.Estimates
open Finset Longitudinal
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ι → ℤ} {i j : ι}

theorem transverse_axis (hn : ∀ i, 1 ≤ n i) (ht : 2 ≤ area n i) :
    ∃ j, j ≠ i ∧ 1 < n j := by
  by_contra hf
  have he : area n i = 1 := by
    apply prod_eq_one
    intro j hj
    have hu : ¬ 1 < n j := fun hu => hf ⟨j,(mem_erase.mp hj).1,hu⟩
    rw [le_antisymm (not_lt.mp hu) (hn j)]
    rfl
  omega

theorem transverse_size (hn : ∀ i, 1 ≤ n i) (hj : j ≠ i) :
    (n i).toNat ≤ area n j := by
  rw [← projection_volume n hj.symm]
  apply Nat.le_mul_of_pos_right
  have hs : n ∈ screen n := mem_screen.mpr fun i => ⟨hn i,le_rfl⟩
  exact prod_pos fun l _ => toNat_pos (mem_screen.mp (projection_mem j i hs) l).1

def transverseSets (n : ι → ℤ) (i : ι) :=
  ((screen n).filter (fun h => area h i < area n i)).biUnion fun h =>
    ((masks (n-h+1)) ×ˢ (screen h)).image (fun p => shift p.1 p.2)

theorem transverse_card (n : ι → ℤ) (i : ι) :
    (transverseSets n i).card ≤
      ∑ h ∈ (screen n).filter (fun h => area h i < area n i), H 2 (n-h+1)*volume h := by
  unfold transverseSets
  apply le_trans card_biUnion_le
  apply sum_le_sum
  intro h _
  apply le_trans card_image_le
  simp [H,card_product,screen_card]

theorem transverse_mem {A : Finset (ι → ℤ)} {x y : ι → ℤ} (ha : A ⊆ screen n)
    (hx : x ∈ A) (hy : y ∈ A) (hj : j ≠ i) (he : x j < y j) :
    A ∈ transverseSets n i := by
  let D := (axes ι).norm A
  let h := n - sides D + 1
  let v := (axes ι).loc A
  have heq : shift D v = A := by simp [D,v,Anchor.norm]
  have hs : D ∈ shapes (axes ι) (screen n) :=
    mem_image.mpr ⟨A,mem_subsets.mpr ⟨⟨x,hx⟩,ha⟩,rfl⟩
  have hm := shape_bounds hs
  have hh : h ∈ screen n := dual_mem hm
  have hv : v ∈ screen h := by
    change v ∈ screen (n - sides D + 1)
    rw [← shape_fits hs,fits_iff (mem_shapes.mp hs).1,heq]
    exact ha
  have hd : D ∈ masks (n-h+1) := by
    dsimp only [h]
    rw [dual_twice,masks_eq_fiber hm]
    exact mem_filter.mpr ⟨hs,rfl⟩
  have ha' : area h i < area n i := by
    apply lt_of_le_of_ne (cross_le hh i)
    intro harea
    have he' := (same_area hh).mp harea j hj
    have hx' : x-v ∈ D := mem_shift.mp (show x ∈ shift D v by rwa [heq])
    have hy' : y-v ∈ D := mem_shift.mp (show y ∈ shift D v by rwa [heq])
    have hl := (low_spec (mem_shapes.mp hs).1 j).2 _ hx'
    have hu := (high_spec (mem_shapes.mp hs).1 j).2 _ hy'
    have h0 : low D = 0 := (mem_shapes.mp hs).2.1
    rw [h0] at hl
    simp only [Pi.zero_apply,Pi.sub_apply] at hl hu
    simp only [h,sides,Pi.add_apply,Pi.sub_apply,Pi.one_apply] at he'
    omega
  exact mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨hh,ha'⟩,
    mem_image.mpr ⟨(D,v),mem_product.mpr ⟨hd,hv⟩,heq⟩⟩

theorem two_slices (hn : ∀ i, 1 ≤ n i) (hj : j ≠ i) (hu : 1 < n j) :
    (2^(n i).toNat - 1)^2 ≤ (transverseSets n i).card := by
  let u := face n j 1
  let v := face n j 2
  let S := (subsets u) ×ˢ (subsets v)
  let f := fun p : Finset (ι → ℤ) × Finset (ι → ℤ) => p.1 ∪ p.2
  have decomp : ∀ p ∈ S, f p ∩ u = p.1 ∧ f p ∩ v = p.2 := by
    rintro ⟨A,B⟩ hp
    obtain ⟨hA,hB⟩ := mem_product.mp hp
    have hA' := (mem_subsets.mp hA).2
    have hB' := (mem_subsets.mp hB).2
    constructor
    · ext x
      rw [mem_inter,mem_union]
      constructor
      · rintro ⟨ha|hb,hx⟩
        · exact ha
        have h1 : x j = 1 := (mem_filter.mp hx).2
        have h2 : x j = 2 := (mem_filter.mp (hB' hb)).2
        omega
      exact fun ha => ⟨Or.inl ha,hA' ha⟩
    · ext x
      rw [mem_inter,mem_union]
      constructor
      · rintro ⟨ha|hb,hx⟩
        · have h1 : x j = 1 := (mem_filter.mp (hA' ha)).2
          have h2 : x j = 2 := (mem_filter.mp hx).2
          omega
        exact hb
      exact fun hb => ⟨Or.inr hb,hB' hb⟩
  have hinj : Set.InjOn f ↑S := by
    intro p hp q hq he
    exact Prod.ext (by rw [← (decomp p hp).1,he,(decomp q hq).1])
      (by rw [← (decomp p hp).2,he,(decomp q hq).2])
  have hs : S.image f ⊆ transverseSets n i := by
    intro T ht
    obtain ⟨⟨A,B⟩,hb,rfl⟩ := mem_image.mp ht
    obtain ⟨hA,hB⟩ := mem_product.mp hb
    obtain ⟨⟨x,hx⟩,hu⟩ := mem_subsets.mp hA
    obtain ⟨⟨y,hy⟩,hv⟩ := mem_subsets.mp hB
    have h1 : x j = 1 := (mem_filter.mp (hu hx)).2
    have h2 : y j = 2 := (mem_filter.mp (hv hy)).2
    exact transverse_mem (union_subset (hu.trans (filter_subset _ _))
      (hv.trans (filter_subset _ _))) (mem_union_left _ hx) (mem_union_right _ hy) hj (by omega)
  have hc := card_le_card hs
  rw [card_image_of_injOn hinj] at hc
  apply le_trans _ hc
  dsimp only [S,u,v]
  rw [card_product,card_subsets,card_subsets,face_card hn le_rfl (hn j),
    face_card hn (by decide : (1:ℤ) ≤ 2) hu,← sq]
  exact Nat.pow_le_pow_left (Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide) (transverse_size hn hj)) _) _

theorem mask_choices (k : ℕ) : 2*(k:ℚ) ≤ (3:ℚ)^k - 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    push_cast
    linarith only [ih,Nat.cast_nonneg (α:=ℚ) k]

theorem search_remainder_lower (hn : ∀ i, 1 ≤ n i) (ht : 2 ≤ area n i) :
    2*((2:ℚ)^(n i).toNat-1)^2 ≤
      3^volume n * remainder n i (searchWeight n) := by
  obtain ⟨j,hj,h1⟩ := transverse_axis hn ht
  have hc := (two_slices hn hj h1).trans (transverse_card n i)
  have hc' : ((2:ℚ)^(n i).toNat-1)^2 ≤
      ∑ h ∈ (screen n).filter (fun h => area h i < area n i),
        (H 2 (n-h+1):ℚ)*(volume h:ℚ) := by
    have hu := Nat.cast_le (α:=ℚ) |>.mpr hc
    rw [Nat.cast_pow,Nat.cast_sub (Nat.one_le_pow _ 2 (by decide))] at hu
    push_cast at hu
    exact hu
  apply le_trans (mul_le_mul_of_nonneg_left hc' (by norm_num : (0:ℚ) ≤ 2))
  rw [remainder,mul_sum,mul_sum]
  apply sum_le_sum
  intro h _
  rw [searchWeight,mul_left_comm ((3:ℚ)^volume n),mul_div_cancel₀ _ (by positivity),
    mul_left_comm (2:ℚ)]
  exact mul_le_mul_of_nonneg_left (mask_choices _) (by positivity)

def axisLine (n : ι → ℤ) (i : ι) (j : ι) := if j = i then n j else 1

theorem patch_remainder_lower (hn : ∀ i, 1 ≤ n i) (ht : 2 ≤ area n i) :
    (2:ℚ)^(n i).toNat / 2^volume n ≤ remainder n i (patchWeight n) := by
  have hm : axisLine n i ∈ screen n := by
    rw [mem_screen]
    intro j
    by_cases hj : j = i <;> simp [axisLine,hj,hn]
  have ha : area (axisLine n i) i = 1 := by
    apply prod_eq_one
    intro j hj
    simp [axisLine,(mem_erase.mp hj).1]
  have hv : volume (axisLine n i) = (n i).toNat := by
    rw [← area_volume _ i,ha,mul_one]
    simp [axisLine]
  have hu : axisLine n i ∈ (screen n).filter (fun h => area h i < area n i) :=
    mem_filter.mpr ⟨hm,by rw [ha]; exact ht⟩
  apply le_trans _ (single_le_sum (f:=patchWeight n) (fun h hh =>
    (patch_majorant n h (mem_filter.mp hh).1).1) hu)
  rw [patchWeight,hv]

theorem search_strict (hn : ∀ i, 1 ≤ n i) (hN : 2 ≤ (n i).toNat) (ht : 2 ≤ area n i) :
    rMain (area n i) * (2*mu (area n i))^(n i).toNat <
      remainder n i (searchWeight n) := by
  have he : (2*mu (area n i))^(n i).toNat =
      (2:ℚ)^(n i).toNat / 3^volume n := by
    rw [mu,mul_pow,← pow_mul,mul_comm (area n i),area_volume,div_pow,one_pow,mul_one_div]
  have hu : 4 ≤ (2:ℚ)^(n i).toNat := by
    exact (by norm_num : (4:ℚ) ≤ 2^2).trans (pow_le_pow_right (by norm_num) hN)
  have hz : (2:ℚ)^(n i).toNat < ((2:ℚ)^(n i).toNat - 1)^2 := by
    nlinarith only [hu,sq_nonneg ((2:ℚ)^(n i).toNat-4)]
  have hs := search_remainder_lower hn ht
  have hb := (r_bounds (show 1 ≤ area n i by omega)).2
  rw [he,← mul_div_assoc,div_lt_iff (by positivity),mul_comm _ ((3:ℚ)^volume n)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb (by positivity))
    (lt_of_lt_of_le (mul_lt_mul_of_pos_left hz (by norm_num)) hs)

theorem patch_strict (hn : ∀ i, 1 ≤ n i) (hN : 2 ≤ (n i).toNat) (ht : 2 ≤ area n i) :
    lam (area n i)^(n i).toNat/(1-lam (area n i)) <
      remainder n i (patchWeight n) := by
  have he : lam (area n i)^(n i).toNat = 1/(2:ℚ)^volume n := by
    rw [lam,← pow_mul,mul_comm (area n i),area_volume,div_pow,one_pow]
  have hb := (lamBounds (show 1 ≤ area n i by omega)).2
  have hu : 4 ≤ (2:ℚ)^(n i).toNat :=
    (by norm_num : (4:ℚ) ≤ 2^2).trans (pow_le_pow_right (by norm_num) hN)
  apply lt_of_lt_of_le _ (patch_remainder_lower hn ht)
  rw [he,div_lt_iff (by linarith : 0 < 1-lam (area n i)),div_mul_eq_mul_div,
    div_lt_div_right (by positivity)]
  nlinarith only [mul_le_mul hu (by linarith : 1/2 ≤ 1-lam (area n i)) (by norm_num) (by positivity)]

end Grid.Estimates
