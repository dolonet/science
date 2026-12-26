import Grid.Uniform

/-! The two errors in Theorem 12 are cardinalities of subfamilies
of distinct functions after undoing the normalization. -/
namespace Grid.Longitudinal
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n h k : ι → ℤ}
variable {i : ι} {T : Finset (ι → ℤ)} {f : Finset (Finset (ι → ℤ))}

noncomputable def shortPatches (n : ι → ℤ) (i : ι) :=
  ((screen n).filter (fun h => area h i < area n i)).biUnion
    (fun h => byMask (screen n) (box h) true)

noncomputable def component (n h : ι → ℤ) :=
  (masks (n-h+1)).biUnion (byStart (screen n))

noncomputable def spreadSearches (n : ι → ℤ) (i : ι) :=
  ((screen n).filter (fun h => area h i < area n i)).biUnion (component n)

theorem patch_card (n : ι → ℤ) (i : ι) :
    ((shortPatches n i).card : ℚ) / 2^volume n = remainder n i (patchWeight n) := by
  rw [shortPatches,card_biUnion]
  · rw [Nat.cast_sum,sum_div]
    exact sum_congr rfl fun h hh => by
      simp [card_mask (box_in_shapes (mem_filter.mp hh).1),box_card,patchWeight]
  intro h hh k hk ne
  have a := (mem_filter.mp hh).1
  have b := (mem_filter.mp hk).1
  apply mask_disjoint (box_in_shapes a) (box_in_shapes b)
  intro eq
  have ha := (masks_iff.mp (box_mem a)).2.2
  have hb := (masks_iff.mp (box_mem b)).2.2
  exact ne (ha.symm.trans ((congrArg sides eq).trans hb))

theorem component_card (hh : h ∈ screen n) :
    (component n h).card = H 2 (n-h+1) * (3^volume h - 1) := by
  have e := dual_mem hh
  have hs : ∀ T ∈ masks (n-h+1), T ∈ shapes (axes ι) (screen n) := by
    rw [masks_eq_fiber e]
    exact fun _ ht => (mem_filter.mp ht).1
  rw [component,card_biUnion (fun _ ht _ hu => start_disjoint (hs _ ht) (hs _ hu)),H,sum_mul]
  exact sum_congr rfl fun T ht => by
    rw [card_byStart (hs _ ht),fits_card e ht,places,dual_twice]; simp

theorem component_disjoint (hh : h ∈ screen n) (hk : k ∈ screen n) (hne : h ≠ k) :
    Disjoint (component n h) (component n k) := by
  rw [component,component,masks_eq_fiber (dual_mem hh),masks_eq_fiber (dual_mem hk)]
  apply disjoint_left.mpr
  intro f ha hb
  obtain ⟨T,ht,hf⟩ := mem_biUnion.mp ha
  obtain ⟨U,hu,hg⟩ := mem_biUnion.mp hb
  obtain ⟨ha,he⟩ := mem_filter.mp ht
  obtain ⟨hb,he'⟩ := mem_filter.mp hu
  have ne : T ≠ U := by
    rintro rfl
    exact hne (by rw [← dual_twice n h,← dual_twice n k,← he,← he'])
  exact disjoint_left.mp (start_disjoint ha hb ne) hf hg

theorem spread_card (n : ι → ℤ) (i : ι) :
    ((spreadSearches n i).card : ℚ) / 3^volume n = remainder n i (searchWeight n) := by
  rw [spreadSearches,card_biUnion
    (fun _ hh _ hk => component_disjoint (mem_filter.mp hh).1 (mem_filter.mp hk).1)]
  rw [Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro h hh
  have ge : 1 ≤ (3:ℕ)^volume h := Nat.one_le_pow _ 3 (by decide)
  rw [component_card (mem_filter.mp hh).1,Nat.cast_mul,Nat.cast_sub ge,
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,mul_div_assoc]
  rfl

def Spread (T : Finset (ι → ℤ)) (i : ι) :=
  ∃ x ∈ T, ∃ y ∈ T, ∃ j, j ≠ i ∧ x j ≠ y j

theorem spread_shift (T : Finset (ι → ℤ)) (z : ι → ℤ) (i : ι) :
    Spread (shift T z) i ↔ Spread T i := by
  constructor
  · rintro ⟨x,hx,y,hy,j,hj,h⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact ⟨a,ha,b,hb,j,hj,fun e => h (congrArg (· + z j) e)⟩
  · rintro ⟨x,hx,y,hy,j,hj,h⟩
    exact ⟨_,shifted hx z,_,shifted hy z,j,hj,fun e => h (add_right_cancel e)⟩

theorem spread_side (hh : h ∈ screen n) (ht : T ∈ masks (n-h+1)) :
    area h i < area n i ↔ Spread T i := by
  obtain ⟨hne,hl,he⟩ := masks_iff.mp ht
  constructor
  · intro hm
    have hc := mt (same_area hh).mpr hm.ne
    push_neg at hc
    obtain ⟨j,hj,hneq⟩ := hc
    obtain ⟨x,hx,ex⟩ := (low_spec hne j).1
    obtain ⟨y,hy,ey⟩ := (high_spec hne j).1
    refine ⟨x,hx,y,hy,j,hj,?_⟩
    rw [ex,ey,hl,Pi.zero_apply]
    have := congrFun he j
    simp only [sides,Pi.add_apply,Pi.one_apply,Pi.sub_apply] at this
    omega
  · rintro ⟨x,hx,y,hy,j,hj,ne⟩
    apply lt_of_le_of_ne (cross_le hh i)
    intro e
    have eq := (same_area hh).mp e j hj
    have := congrFun he j
    have h₁ := (low_spec hne j).2 x hx
    have h₂ := (low_spec hne j).2 y hy
    have h₃ := (high_spec hne j).2 x hx
    have h₄ := (high_spec hne j).2 y hy
    simp only [sides,Pi.add_apply,Pi.one_apply,Pi.sub_apply,hl,Pi.zero_apply] at this h₁ h₂
    omega

theorem spread_iff :
    f ∈ spreadSearches n i ↔
      ∃ A B T, Valid (screen n) A B T ∧ f = table (screen n) A B T ∧ Spread T i := by
  constructor
  · intro hm
    obtain ⟨h,hh,hf⟩ := mem_biUnion.mp hm
    obtain ⟨hh,hlt⟩ := mem_filter.mp hh
    obtain ⟨T,ht,hg⟩ := mem_biUnion.mp hf
    have hs := (spread_side hh ht).mp hlt
    rw [masks_eq_fiber (dual_mem hh),mem_filter] at ht
    obtain ⟨A,B,hv,ef⟩ := (mem_start ht.1).mp hg
    exact ⟨A,B,T,hv,ef,hs⟩
  · rintro ⟨A,B,T,hv,rfl,ht⟩
    let o := axes ι
    let U := o.norm T
    have k := hv.rebase (o.loc T)
    have hu : U ∈ shapes o (screen n) := mem_shapes.mpr
      ⟨k.active,o.loc_norm hv.active,k.mask.mono ((dual_fits k.active).mpr k.fits)⟩
    have hh := dual_mem (shape_bounds (n:=n) hu)
    have hm : U ∈ masks (n-(n-sides U+1)+1) := by
      rw [dual_twice,masks_eq_fiber (shape_bounds (n:=n) hu)]
      exact mem_filter.mpr ⟨hu,rfl⟩
    have hlt := (spread_side (i:=i) hh hm).mpr
      ((spread_shift T (-(o.loc T)) i).mpr ht)
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hh,hlt⟩,mem_biUnion.mpr
      ⟨_,hm,(mem_start hu).mpr ⟨_,_,k,(rebase_table ..).symm⟩⟩⟩

theorem concrete_errors (hn : ∀ j, 1 ≤ n j) (i : ι) (hN : 2 ≤ (n i).toNat) :
    Estimates.Uniform (n i).toNat (area n i) (counts n)
      ((shortPatches n i).card / (2:ℚ)^volume n)
      ((spreadSearches n i).card / (3:ℚ)^volume n) := by
  have hi := Estimates.transverse_rectangles hN _ (patch_majorant n)
  have hr := Estimates.transverse_rectangles hN _ (search_majorant n)
  rw [patch_card,spread_card]
  exact ⟨theorem12_figures hn i hN,patch_exact hn i,theorem12_full hn i hN,
    search_exact hn i,theorem12_good hn i hN,⟨hi.1,hi.2⟩,⟨hr.1,hr.2⟩,
    fun ht => ⟨Estimates.transverse_row n i ht _,Estimates.transverse_row n i ht _⟩⟩

end Grid.Longitudinal
