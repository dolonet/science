import Grid.IsolationRules

/-!
# Supplement to Section 5. Witnesses on every rectangle of the stated size
-/

namespace Grid.Classes
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}

def corners (n : ι → ℤ) := ({0,n-1} : Finset (ι → ℤ))

theorem corners_mask (hn : ∀ i, 1 ≤ n i) : corners n ∈ masks n := by
  have ha : 0 ∈ corners n := by simp [corners]
  have hb : n-1 ∈ corners n := by simp [corners]
  have ne : (corners n).Nonempty := ⟨_,ha⟩
  have hs : corners n ⊆ box n := by
    have hh := (masks_iff.mp (box_mem (full_sides hn))).1
    obtain ⟨a,b⟩ := rect_ends hh
    exact insert_subset a (singleton_subset_iff.mpr b)
  rw [masks_iff]
  refine ⟨ne,?_,?_⟩
  · funext i
    obtain ⟨⟨a,h,e⟩,le⟩ := low_spec ne i
    exact le_antisymm (le _ ha) (e ▸ (mem_rect.mp (hs h) i).1)
  · have eq : high (corners n) = n - 1 := by
      funext i
      obtain ⟨⟨b,h,e⟩,le⟩ := high_spec ne i
      exact le_antisymm (e ▸ (mem_rect.mp (hs h) i).2) (le _ hb)
    rw [sides,eq,sub_add_cancel]

theorem corner_data (hn : ∀ i, 1 ≤ n i) (hx : 3 ≤ volume n) :
    corners n ∈ shapes (axes ι) (screen n) ∧ (corners n).card < (screen n).card ∧
    hull (corners n) ≠ corners n := by
  have hm := corners_mask (n:=n) hn
  rw [masks_eq_fiber (full_sides hn),mem_filter] at hm
  have small : (corners n).card ≤ 2 :=
    (card_insert_le _ _).trans (by rw [card_singleton])
  refine ⟨hm.1,by rw [screen_card]; omega,?_⟩
  intro eq
  have hc := congrArg Finset.card eq
  rw [shape_hull hm.1,hm.2,box_card] at hc
  change volume n = (corners n).card at hc
  omega

theorem single_data (hn : ∀ i, 1 ≤ n i) :
    ({0} : Finset (ι → ℤ)) ∈ shapes (axes ι) (screen n) ∧
    fits (screen n) {0} = screen n ∧ hull {0} = ({0} : Finset (ι → ℤ)) := by
  have one : (1 : ι → ℤ) ∈ screen n := mem_screen.mpr fun i => ⟨le_rfl,hn i⟩
  have eq : box (1 : ι → ℤ) = {0} := by
    ext x
    rw [box,sub_self,mem_rect,mem_singleton]
    constructor
    · exact fun h => funext fun i => le_antisymm (h i).2 (h i).1
    · rintro rfl
      exact fun _ => ⟨le_rfl,le_rfl⟩
  have hs := box_in_shapes one
  have e := (masks_iff.mp (box_mem one)).2.2
  rw [← eq,shape_fits hs,shape_hull hs,e,sub_add_cancel]
  exact ⟨hs,rfl,rfl⟩

theorem full_black (hn : ∀ i, 1 ≤ n i) :
    ((rectangle hn).having (true,true,true,true,true)).Nonempty := by
  rw [Family.row11111]
  have h := full_sides hn
  exact ⟨_,mem_inter.mpr ⟨mem_image_of_mem _ (box_in_shapes h),
    (figure_search_iff (box_in_shapes h)).mpr (masks_iff.mp (box_mem h)).2.2⟩⟩

theorem singleton_figure (hn : ∀ i, 1 ≤ n i) (hx : 2 ≤ volume n) :
    ((rectangle hn).having (true,true,false,false,false)).Nonempty := by
  rw [Family.row11000]
  obtain ⟨hd,hf,_⟩ := single_data (n:=n) hn
  refine ⟨_,mem_sdiff.mpr ⟨mem_image_of_mem _ hd,?_⟩⟩
  intro he
  have := (one_shift_iff hd).mpr ((figure_search_iff hd).mp he)
  rw [hf,screen_card] at this
  omega

theorem any_black (hn : ∀ i, 1 ≤ n i) (hx : 2 ≤ volume n) :
    ((rectangle hn).having (false,true,true,true,true)).Nonempty := by
  rw [Family.row01111]
  obtain ⟨hd,_,hh⟩ := single_data (n:=n) hn
  have h := full_choice hd
  refine ⟨_,mem_sdiff.mpr ⟨mem_inter.mpr ⟨(rule_dictionary hd Subset.rfl h).mpr
    ⟨singleton_nonempty _,rfl,rfl⟩,(rule_patch hd Subset.rfl h).mpr ⟨rfl,hh⟩⟩,
    rule_small hd Subset.rfl h ?_⟩⟩
  rw [card_singleton,screen_card]
  exact hx

theorem both_black (hn : ∀ i, 1 ≤ n i) (hx : 3 ≤ volume n) :
    ((rectangle hn).having (false,true,false,true,true)).Nonempty := by
  rw [Family.row01011]
  obtain ⟨hd,_,hh⟩ := corner_data (n:=n) hn hx
  have h := full_choice hd
  refine ⟨_,mem_sdiff.mpr ⟨mem_inter.mpr ⟨(rule_dictionary hd Subset.rfl h).mpr
    ⟨(mem_shapes.mp hd).1,rfl,rfl⟩,rule_search hd Subset.rfl h⟩,?_⟩⟩
  exact fun hp => hh ((rule_patch hd Subset.rfl h).mp hp).2

theorem zero_function (hn : ∀ i, 1 ≤ n i) :
    ((rectangle hn).having (false,true,false,false,false)).Nonempty := by
  rw [Family.row01000]
  refine ⟨∅,mem_sdiff.mpr ⟨mem_dictionaries.mpr
    ⟨∅,by simp,by simp⟩,?_⟩⟩
  intro h
  rcases mem_union.mp h with hv|hr
  · obtain ⟨A,ha,e⟩ := mem_image.mp hv
    obtain ⟨v,hv⟩ := (mem_shapes.mp ha).2.2
    exact not_nonempty_empty (e ▸ (show (figure (screen n) A).Nonempty from
      ⟨_,mem_image_of_mem _ hv⟩))
  · obtain ⟨A,B,T,hv,e⟩ := mem_searches.mp (mem_inter.mp hr).2
    obtain ⟨v,hv'⟩ := hv.active
    exact not_mem_empty _ (e.symm ▸ hv.black_mem hv' : shift A v ∈ (∅ : Finset _))


theorem any_white (hn : ∀ i, 1 ≤ n i) :
    ((rectangle hn).having (false,false,true,true,true)).Nonempty := by
  rw [Family.row00111]
  obtain ⟨hd,_,hh⟩ := single_data (n:=n) hn
  have h := full_choice hd
  refine ⟨_,mem_sdiff.mpr ⟨(rule_patch hd (empty_subset _) h).mpr ⟨rfl,hh⟩,?_⟩⟩
  exact fun hp => not_nonempty_empty ((rule_dictionary hd (empty_subset _) h).mp hp).1

theorem both_white (hn : ∀ i, 1 ≤ n i) (hx : 3 ≤ volume n) :
    ((rectangle hn).having (false,false,false,true,true)).Nonempty := by
  rw [Family.row00011]
  obtain ⟨hd,_,hh⟩ := corner_data (n:=n) hn hx
  have h := full_choice hd
  refine ⟨_,mem_sdiff.mpr ⟨(rule_full hd (empty_subset _) h).mpr rfl,?_⟩⟩
  intro e
  rcases mem_union.mp e with hp|hm
  · exact hh ((rule_patch hd (empty_subset _) h).mp hp).2
  · exact not_nonempty_empty ((rule_dictionary hd (empty_subset _) h).mp (mem_inter.mp hm).1).1

theorem first_black (hn : ∀ i, 1 ≤ n i) (hx : 2 ≤ volume n) :
    ((rectangle hn).having (false,false,false,false,true)).Nonempty := by
  rw [Family.row00001]
  obtain ⟨hd,hf,_⟩ := single_data (n:=n) hn
  have hx1 : (1 : ι → ℤ) ∈ screen n := mem_screen.mpr fun i => ⟨le_rfl,hn i⟩
  have ht : {1} ∈ subsets (fits (screen n) {0}) :=
    mem_subsets.mpr ⟨singleton_nonempty _,by rw [hf]; exact singleton_subset_iff.mpr hx1⟩
  refine ⟨_,mem_sdiff.mpr ⟨rule_search hd Subset.rfl ht,?_⟩⟩
  intro hs
  have hc := congrArg Finset.card ((rule_full hd Subset.rfl ht).mp hs)
  rw [hf,screen_card,card_singleton] at hc
  omega

theorem one_function (hn : ∀ i, 1 ≤ n i) :
    ((rectangle hn).having (false,false,false,false,false)).Nonempty := by
  rw [Family.row00000]
  refine ⟨(screen n).powerset,mem_sdiff.mpr ⟨mem_powerset.mpr Subset.rfl,?_⟩⟩
  intro h
  rcases mem_union.mp h with hm|hr
  · obtain ⟨D,hd,e⟩ := mem_dictionaries.mp hm
    have he : ∅ ∈ D.biUnion (figure (screen n)) := by rw [← e]; simp
    obtain ⟨A,ha,hf⟩ := mem_biUnion.mp he
    have ne := (hd _ ha).1
    obtain ⟨_,v,eq⟩ := (mem_figure ne).mp hf
    exact not_nonempty_empty (eq ▸ (nonempty_shift.mpr ne : (shift A v).Nonempty))
  · obtain ⟨A,B,T,hv,e⟩ := mem_searches.mp hr
    have h₀ : ∅ ∈ table (screen n) A B T := by rw [← e]; simp
    have h₁ : screen n ∈ table (screen n) A B T := by rw [← e]; simp
    obtain ⟨_,v,_,ma,_⟩ := mem_table.mp h₀
    obtain ⟨_,u,hu,_,mb⟩ := mem_table.mp h₁
    obtain ⟨x,hx⟩ := hv.mask
    rcases mem_union.mp hx with ha|hb
    · exact not_mem_empty _ (ma (shifted ha v))
    · exact disjoint_left.mp mb (shifted hb u) (hv.white hu (shifted hb u))

end Grid.Classes

