import Grid.IsolationWitnesses

/-!
# Supplement to Section 5. Sharpness of the minimum sizes in the membership table
-/

namespace Grid.Classes
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}
variable {D : Finset (ι → ℤ)}

theorem small_hull (hx : volume n ≤ 2) (hd : D ∈ shapes (axes ι) (screen n)) :
    hull D = D := by
  have ne := (mem_shapes.mp hd).1
  have le : (hull D).card ≤ volume n := by
    rw [shape_hull hd,box_card]
    exact prod_le_prod' fun k _ => Int.toNat_le_toNat (mem_screen.mp (shape_bounds hd) k).2
  by_cases h : D.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h
    apply Subset.antisymm _ (subset_hull ne)
    intro y hy
    apply mem_singleton.mpr
    funext k
    obtain ⟨⟨a,ha,ea⟩,_⟩ := low_spec ne k
    obtain ⟨⟨b,hb,eb⟩,_⟩ := high_spec ne k
    rw [mem_singleton] at ha hb
    subst a; subst b
    have := mem_rect.mp hy k
    omega
  have := card_pos.mpr ne
  exact (eq_of_subset_of_card_le (subset_hull ne) (by omega)).symm

theorem small_patches (hx : volume n ≤ 2) :
    fullSearches (screen n) = patches n := by
  apply Subset.antisymm _ (patches_sub n)
  intro f hf
  obtain ⟨D,hd,A,ha,T,ht,rfl,e⟩ := (mem_rules (n:=n) true).mp hf
  exact (rule_patch hd ha ht).mpr ⟨e rfl,small_hull hx hd⟩

theorem only_shift (hx : volume n = 1) (hd : D ∈ shapes (axes ι) (screen n)) :
    (fits (screen n) D).card = 1 := by
  obtain ⟨ne,_,hf⟩ := mem_shapes.mp hd
  obtain ⟨x,hx'⟩ := ne
  have hs : fits (screen n) D ⊆ fits (screen n) {x} := by
    intro v hv
    exact (fits_iff (singleton_nonempty x)).mpr
      ((shift_subset (singleton_subset_iff.mpr hx') v).trans ((fits_iff (mem_shapes.mp hd).1).mp hv))
  have hl := card_le_card hs
  rw [fits_one,shift_card,screen_card,hx] at hl
  exact le_antisymm hl (card_pos.mpr hf)

theorem one_full (hx : volume n = 1) : searches (screen n) = fullSearches (screen n) := by
  apply Subset.antisymm _ (full_sub _)
  intro f hf
  obtain ⟨D,hd,A,ha,T,ht,rfl,_⟩ := (mem_rules (n:=n) false).mp hf
  obtain ⟨ne,sub⟩ := mem_subsets.mp ht
  exact (rule_full hd ha ht).mpr (eq_of_subset_of_card_le sub
    (by rw [only_shift hx hd];exact card_pos.mpr ne))

theorem one_figures (hx : volume n = 1) :
    figures (axes ι) (screen n) ⊆ searches (screen n) := by
  intro f hf
  obtain ⟨D,hd,rfl⟩ := mem_image.mp hf
  exact (figure_search_iff hd).mpr ((one_shift_iff hd).mp (only_shift hx hd))

theorem one_representable (hx : volume n = 1) :
    figures (axes ι) (screen n) =
      dictionaries (axes ι) (screen n) ∩ searches (screen n) := by
  have e : searches (screen n) = patches n := (one_full hx).trans (small_patches (by omega))
  apply eq_of_subset_of_card_le
  · exact fun _ h => mem_inter.mpr ⟨figures_sub _ _ h,one_figures hx h⟩
  rw [e,card_representable_patches]

theorem strict (hn : ∀ i, 1 ≤ n i) (hx : 3 ≤ volume n) :
    let F := rectangle hn
    F.V ⊂ F.M ∧ F.M ⊂ F.U ∧ F.I ⊂ F.S ∧ F.S ⊂ F.R ∧ F.R ⊂ F.U := by
  let F := rectangle hn
  have a := zero_function hn
  have b := one_function hn
  have c := both_white hn hx
  have d := first_black (n:=n) hn (by omega)
  rw [Family.row01000] at a
  rw [Family.row00000] at b
  rw [Family.row00011] at c
  rw [Family.row00001] at d
  obtain ⟨x,hx'⟩ := a
  obtain ⟨y,hy⟩ := b
  obtain ⟨z,hz⟩ := c
  obtain ⟨w,hw⟩ := d
  obtain ⟨xm,nx⟩ := mem_sdiff.mp hx'
  obtain ⟨yu,ny⟩ := mem_sdiff.mp hy
  obtain ⟨zs,nz⟩ := mem_sdiff.mp hz
  obtain ⟨wr,nw⟩ := mem_sdiff.mp hw
  exact ⟨⟨F.vm,fun h => nx (mem_union.mpr (Or.inl (h xm)))⟩,
    ⟨F.mu,fun h => ny (mem_union.mpr (Or.inl (h yu)))⟩,
    ⟨F.isub,fun h => nz (mem_union.mpr (Or.inl (h zs)))⟩,
    ⟨F.sr,fun h => nw (h wr)⟩,
    ⟨F.ru,fun h => ny (mem_union.mpr (Or.inr (h yu)))⟩⟩

end Grid.Classes

