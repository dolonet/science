import Grid.IsolationClasses

/-!
# Rectangular patches and their intersections

A representable patch has a nonempty black support A with the same box
as its mask. Once A is normalized the patch is determined, because every
cell in its box outside A must be white.
-/

namespace Grid.Classes
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n h : ι → ℤ} {A E : Finset (ι → ℤ)} {f : Finset (Finset (ι → ℤ))}

noncomputable def patch (n h : ι → ℤ) (A : Finset (ι → ℤ)) :=
  table (screen n) A (box h \ A) (fits (screen n) (box h))

theorem mem_patches :
    f ∈ patches n ↔ ∃ h ∈ screen n, ∃ A ⊆ box h, f = patch n h A := by
  constructor
  · intro hm
    obtain ⟨h,hh,hf⟩ := mem_biUnion.mp hm
    obtain ⟨⟨A,T⟩,hp,rfl⟩ := mem_image.mp hf
    obtain ⟨ha,ht⟩ := mem_product.mp hp
    have eq : T = fits (screen n) (box h) := mem_singleton.mp ht
    subst T
    exact ⟨h,hh,A,mem_powerset.mp ha,rfl⟩
  · rintro ⟨h,hh,A,ha,rfl⟩
    exact mem_biUnion.mpr ⟨h,hh,mem_image.mpr ⟨(A,fits (screen n) (box h)),
      mem_product.mpr ⟨mem_powerset.mpr ha,mem_singleton_self _⟩,rfl⟩⟩

theorem patch_valid (hh : h ∈ screen n) (ha : A ⊆ box h) :
    Valid (screen n) A (box h \ A) (fits (screen n) (box h)) :=
  mask_valid (b:=true) (box_in_shapes hh) (mem_singleton_self _) (mem_powerset.mpr ha)

theorem patches_sub (n : ι → ℤ) : patches n ⊆ fullSearches (screen n) := by
  intro f hf
  obtain ⟨h,hh,A,ha,rfl⟩ := mem_patches.mp hf
  exact mem_full.mpr ⟨_,_,_,patch_valid hh ha,rfl,by rw [union_sdiff_of_subset ha]⟩

theorem patch_good (hh : h ∈ screen n) (ha : A ⊆ box h) :
    Dictionary (screen n) (patch n h A) ↔ A ∈ masks h := by
  have eq : hull (box h) = box h := by
    rw [shape_hull (box_in_shapes hh),(masks_iff.mp (box_mem hh)).2.2]
  rw [patch,theorem4_rectangle (patch_valid hh ha),union_sdiff_of_subset ha,eq,masks_iff]
  constructor
  · rintro ⟨hne,_,e⟩
    have he : (hull A).Nonempty := hne.mono (subset_hull hne)
    obtain ⟨hl,hu⟩ := rect_ends he
    change low A ∈ hull A at hl
    change high A ∈ hull A at hu
    rw [e] at hl hu
    obtain ⟨hl',hu'⟩ := rect_ends (show (box h).Nonempty by rwa [e] at he)
    change (0 : ι → ℤ) ∈ box h at hl'
    change h-1 ∈ box h at hu'
    rw [← e] at hl' hu'
    have lowEq : low A = 0 := funext fun i =>
      le_antisymm (mem_rect.mp hl' i).1 (mem_rect.mp hl i).1
    have hiEq : high A = h-1 := funext fun i =>
      le_antisymm (mem_rect.mp hu i).2 (mem_rect.mp hu' i).2
    exact ⟨hne,lowEq,by rw [sides,hiEq,sub_add_cancel]⟩
  · rintro ⟨hn,hl,he⟩
    exact ⟨hn,rfl,by rw [hull,hl,show high A = h-1 from eq_sub_of_add_eq he]; rfl⟩

theorem patch_unique {k : ι → ℤ} {B : Finset (ι → ℤ)}
    (hh : h ∈ screen n) (ha : A ⊆ box h)
    (hk : k ∈ screen n) (hb : B ⊆ box k) (eq : patch n h A = patch n k B) :
    A = B := by
  have he := mask_unique (b:=true) (box_in_shapes hh) (box_in_shapes hk)
    (mem_powerset.mpr ha) (mem_singleton_self _)
    (mem_powerset.mpr hb) (mem_singleton_self _) eq
  exact he.2.1

theorem representable_patches (n : ι → ℤ) :
    dictionaries (axes ι) (screen n) ∩ patches n =
      (shapes (axes ι) (screen n)).image (fun A => patch n (sides A) A) := by
  ext f
  rw [mem_inter,mem_dictionaries]
  constructor
  · rintro ⟨hd,hf⟩
    obtain ⟨h,hh,A,ha,rfl⟩ := mem_patches.mp hf
    have hm := (patch_good hh ha).mp hd
    rw [masks_eq_fiber hh,mem_filter] at hm
    exact mem_image.mpr ⟨A,hm.1,by rw [hm.2]⟩
  · intro hf
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hf
    have hh := shape_bounds ha
    have hs : A ⊆ box (sides A) := by
      rw [← shape_hull ha]; exact subset_hull (mem_shapes.mp ha).1
    exact ⟨(patch_good hh hs).mpr (by rw [masks_eq_fiber hh];exact mem_filter.mpr ⟨ha,rfl⟩),
      mem_patches.mpr ⟨_,hh,A,hs,rfl⟩⟩

theorem card_representable_patches (n : ι → ℤ) :
    (dictionaries (axes ι) (screen n) ∩ patches n).card =
      (figures (axes ι) (screen n)).card := by
  rw [representable_patches,window_count_figures]
  apply card_image_of_injOn
  intro A ha B hb eq
  exact patch_unique (shape_bounds ha)
    (by rw [← shape_hull ha]; exact subset_hull (mem_shapes.mp ha).1)
    (shape_bounds hb) (by rw [← shape_hull hb]; exact subset_hull (mem_shapes.mp hb).1) eq


theorem full_sides (hn : ∀ i, 1 ≤ n i) : n ∈ screen n :=
  mem_screen.mpr fun i => ⟨hn i,le_rfl⟩

theorem screen_unit (ι : Type) [Fintype ι] [DecidableEq ι] :
    screen (1 : ι → ℤ) = {1} := by
  ext x
  rw [mem_screen,mem_singleton]
  constructor
  · intro h
    exact funext fun i => le_antisymm (h i).2 (h i).1
  · rintro rfl
    exact fun _ => ⟨le_rfl,le_rfl⟩

theorem full_shifts (hn : ∀ i, 1 ≤ n i) :
    fits (screen n) (box n) = {1} := by
  have hh := full_sides hn
  rw [shape_fits (box_in_shapes hh),(masks_iff.mp (box_mem hh)).2.2,sub_self,zero_add,
    screen_unit]

theorem screen_shift (n : ι → ℤ) : shift (box n) 1 = screen n := by
  ext x
  rw [mem_shift,box,mem_rect,mem_screen]
  apply forall_congr'
  intro i
  simp only [Pi.zero_apply, Pi.one_apply,Pi.sub_apply]
  omega

theorem singleton_patch (hn : ∀ i, 1 ≤ n i) (he : E ⊆ screen n) :
    {E} ∈ patches n := by
  let A := shift E (-1)
  have eq : shift A 1 = E := by simp [A]
  have ha : A ⊆ box n := by
    have := shift_subset he (-1)
    rw [← screen_shift n,shift_shift,add_neg_self,shift_zero] at this
    exact this
  have hv := patch_valid (full_sides hn) ha
  have sh := full_shifts hn
  refine mem_patches.mpr ⟨n,full_sides hn,A,ha,?_⟩
  ext F
  rw [mem_singleton,patch]
  constructor
  · rintro rfl
    rw [← eq]
    exact hv.black_mem (by rw [sh]; simp)
  · intro hf
    obtain ⟨hs,v,hv,ma,mb⟩ := mem_table.mp hf
    rw [sh,mem_singleton] at hv
    subst v
    rw [eq] at ma
    refine Subset.antisymm ?_ ma
    intro x hx
    by_contra hn
    have hx' : x ∈ shift (box n) 1 := by rw [screen_shift]; exact hs hx
    have hne : x ∉ shift A 1 := by rw [eq]; exact hn
    exact disjoint_left.mp mb (mem_shift.mpr
      (mem_sdiff.mpr ⟨mem_shift.mp hx',fun h => hne (mem_shift.mpr h)⟩)) hx

theorem universal_dictionaries (hn : ∀ i, 1 ≤ n i) :
    unions (patches n) = universeOf (screen n) ∧
    unions (fullSearches (screen n)) = universeOf (screen n) ∧
    unions (searches (screen n)) = universeOf (screen n) := by
  have fs := full_sub (screen n)
  have ps := patches_sub n
  have ss := searches_sub (screen n)
  exact ⟨unions_all (ps.trans (fs.trans ss)) (fun _ => singleton_patch hn),
    unions_all (fs.trans ss) (fun _ he => ps (singleton_patch hn he)),
    unions_all ss (fun _ he => fs (ps (singleton_patch hn he)))⟩

end Grid.Classes

