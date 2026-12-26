import Grid.Boxes
import Grid.Dual

/-! Theorem 10. Count normalized masks of exact sides. A nonempty mask
with s occupied cells admits (c - 1)^s choices of nonempty labels. -/
namespace Grid
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A B D T : Finset (ι → ℤ)} {n v l u h : ι → ℤ}

def masks (h : ι → ℤ) := (subsets (box h)).filter (fun D => low D = 0 ∧ sides D = h)

def H (c : ℕ) (h : ι → ℤ) := ∑ D ∈ masks h, (c-1)^D.card
def spanningBlack (h : ι → ℤ) := ∑ D ∈ masks h, 2^(volume h - D.card)

theorem masks_iff : D ∈ masks h ↔ D.Nonempty ∧ low D = 0 ∧ sides D = h := by
  rw [masks,mem_filter,mem_subsets]
  constructor
  · exact fun ⟨⟨a,_⟩,b,c⟩ => ⟨a,b,c⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨⟨a,by simpa [box,sides,hull,b] using subset_hull a⟩,b,rfl⟩

theorem box_mem (hh : h ∈ screen n) : box h ∈ masks h := by
  have hn : (0 : ι → ℤ) ∈ box h := by
    refine mem_rect.mpr (fun i => ?_)
    have := (mem_screen.mp hh i).1
    simp only [Pi.zero_apply, Pi.sub_apply,Pi.one_apply]; omega
  have ne : (box h).Nonempty := ⟨0,hn⟩
  have hm := (rect_ends ne).2
  rw [masks_iff]
  refine ⟨ne,?_,?_⟩
  · funext i
    obtain ⟨⟨x,hx,he⟩,hl⟩ := low_spec ne i
    exact le_antisymm (hl _ hn) (he ▸ (mem_rect.mp hx i).1)
  · have eq : high (box h) = h-1 := by
      funext i
      obtain ⟨⟨x,hx,he⟩,hu⟩ := high_spec ne i
      exact le_antisymm (he ▸ (mem_rect.mp hx i).2) (hu _ hm)
    rw [sides,eq,sub_add_cancel]

theorem masks_eq_fiber (hh : h ∈ screen n) :
    masks h = (shapes (axes ι) (screen n)).filter (fun D => sides D = h) := by
  ext D
  rw [masks_iff,mem_filter,mem_shapes]
  constructor
  · rintro ⟨hne,hl,rfl⟩
    refine ⟨⟨hne,hl,1,?_⟩,rfl⟩
    rw [feasible_rectangle hne,hl,sub_zero]
    apply mem_rect.mpr
    intro i
    have := (mem_screen.mp hh i).2
    simp only [Pi.one_apply,Pi.sub_apply,sides,Pi.add_apply] at this ⊢
    omega
  · exact fun ⟨⟨a,b,_⟩,c⟩ => ⟨a,b,c⟩

theorem box_in_shapes (hh : h ∈ screen n) : box h ∈ shapes (axes ι) (screen n) :=
  (mem_filter.mp (show box h ∈ (shapes (axes ι) (screen n)).filter (fun D => sides D = h)
    by rw [← masks_eq_fiber hh]; exact box_mem hh)).1

theorem sum_shapes (n : ι → ℤ) (f : Finset (ι → ℤ) → ℕ) :
    ∑ D ∈ shapes (axes ι) (screen n), f D =
    ∑ h ∈ screen n, ∑ D ∈ masks h, f D := by
  rw [← sum_fiberwise_of_maps_to (fun _ hd => shape_bounds (n:=n) hd) f]
  exact sum_congr rfl fun h hh => by rw [masks_eq_fiber hh]

theorem fits_card (hh : h ∈ screen n) (hd : D ∈ masks h) :
    (fits (screen n) D).card = places n h := by
  rw [masks_eq_fiber hh,mem_filter] at hd
  rw [shape_fits hd.1,hd.2,screen_card,places]

theorem theorem10_figures (n : ι → ℤ) :
    (figures (axes ι) (screen n)).card = ∑ h ∈ screen n, H 2 h := by
  rw [window_count_figures]
  simpa [H] using sum_shapes n (fun _ => 1)

theorem theorem10_full (n : ι → ℤ) :
    (fullSearches (screen n)).card = ∑ h ∈ screen n, H 3 h := by
  rw [window_count_full (axes ι)]
  exact sum_shapes n (fun D => 2^D.card)

theorem theorem10_searches (n : ι → ℤ) :
    (searches (screen n)).card = ∑ h ∈ screen n, H 3 h * (2^places n h - 1) := by
  rw [window_count_search (axes ι), sum_shapes]
  apply sum_congr rfl
  intro h hh
  rw [H,sum_mul]
  exact sum_congr rfl fun D hd => by rw [fits_card hh hd]

theorem theorem10_dual (n : ι → ℤ) :
    (searches (screen n)).card = ∑ h ∈ screen n, H 2 h * (3^places n h - 1) := by
  rw [dual_count (axes ι),sum_shapes]
  apply sum_congr rfl
  intro h hh
  rw [H,sum_mul]
  exact sum_congr rfl fun D hd => by simp [fits_card hh hd]

theorem theorem10_good (n : ι → ℤ) :
    (good (screen n)).card = ∑ h ∈ screen n, spanningBlack h := by
  rw [window_count_good (axes ι),sum_shapes]
  apply sum_congr rfl
  intro h hh
  apply sum_congr rfl
  intro D hd
  rw [masks_eq_fiber hh,mem_filter] at hd
  obtain ⟨hn,_,hf⟩ := mem_shapes.mp hd.1
  rw [double_fits hn hf,shape_hull hd.1,hd.2,box_card]

/-- Full searches on masks that specify every cell of a box. -/
noncomputable def patches (n : ι → ℤ) :=
  (screen n).biUnion (fun h => byMask (screen n) (box h) true)

theorem theorem10_patches (n : ι → ℤ) :
    (patches n).card = ∑ h ∈ screen n, 2^volume h := by
  unfold patches
  rw [card_biUnion]
  · exact sum_congr rfl fun h hh => by simp [card_mask (box_in_shapes hh),box_card]
  intro h hh l hl ne
  apply mask_disjoint (box_in_shapes hh) (box_in_shapes hl)
  intro eq
  have a := (masks_iff.mp (box_mem hh)).2.2
  have b := (masks_iff.mp (box_mem hl)).2.2
  exact ne (a.symm.trans ((congrArg sides eq).trans b))

end Grid

