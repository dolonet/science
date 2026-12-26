import Grid.IsolationPatches

/-!
# Section 5. Whole figures that are single searches

A normalized figure with just one feasible shift spans the entire screen.
Its lone translate is accepted by one full-screen patch, including when
the other cells of the screen are white.
-/

namespace Grid.Classes
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ι → ℤ} {A : Finset (ι → ℤ)}

theorem one_shift_iff (ha : A ∈ shapes (axes ι) (screen n)) :
    (fits (screen n) A).card = 1 ↔ sides A = n := by
  rw [shape_fits ha]
  constructor
  · intro hm
    obtain ⟨v,hv⟩ := card_eq_one.mp hm
    have ne : (screen (n-sides A+1)).Nonempty := by rw [hv]; exact singleton_nonempty _
    obtain ⟨hl,hu⟩ := rect_ends ne
    change (1 : ι → ℤ) ∈ screen (n-sides A+1) at hl
    change n-sides A+1 ∈ screen (n-sides A+1) at hu
    rw [hv,mem_singleton] at hl hu
    have e : n - sides A = 0 := add_right_cancel
      ((hu.trans hl.symm).trans (zero_add _).symm)
    exact (sub_eq_zero.mp e).symm
  · rintro e
    rw [e,sub_self,zero_add,screen_unit,card_singleton]

theorem figure_search_iff (ha : A ∈ shapes (axes ι) (screen n)) :
    figure (screen n) A ∈ searches (screen n) ↔ sides A = n := by
  obtain ⟨ne,_,v,hv⟩ := mem_shapes.mp ha
  have he := (fits_iff ne).mp hv
  have h := proposition5 (axes ι) (nonempty_shift.mpr ne) he
  rw [figure_eq ne,fits_shift ne,shift_card,one_shift_iff ha] at h
  exact mem_searches.trans h

theorem figure_singleton (ha : A ∈ shapes (axes ι) (screen n)) (e : sides A = n) :
    figure (screen n) A = {shift A 1} := by
  rw [figure,shape_fits ha,e,sub_self,zero_add,screen_unit,image_singleton]

theorem figure_intersections (hn : ∀ i, 1 ≤ n i) :
    let V := figures (axes ι) (screen n)
    V ∩ searches (screen n) = V ∩ patches n ∧
    V ∩ fullSearches (screen n) = V ∩ patches n := by
  let V := figures (axes ι) (screen n)
  have incl : V ∩ searches (screen n) ⊆ V ∩ patches n := by
    intro f hf
    obtain ⟨hv,hr⟩ := mem_inter.mp hf
    refine mem_inter.mpr ⟨hv,?_⟩
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hv
    have e := (figure_search_iff ha).mp hr
    rw [figure_singleton ha e]
    apply singleton_patch hn
    exact (fits_iff (mem_shapes.mp ha).1).mp
      (by rw [shape_fits ha,e,sub_self,zero_add,screen_unit]; simp)
  have p := patches_sub n
  have s := full_sub (screen n)
  have sub₁ : V ∩ patches n ⊆ V ∩ fullSearches (screen n) :=
    fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,p (mem_inter.mp h).2⟩
  have sub₂ : V ∩ fullSearches (screen n) ⊆ V ∩ searches (screen n) :=
    fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,s (mem_inter.mp h).2⟩
  exact ⟨Subset.antisymm incl (sub₁.trans sub₂),Subset.antisymm (sub₂.trans incl) sub₁⟩

theorem figure_searches (hn : ∀ i, 1 ≤ n i) :
    figures (axes ι) (screen n) ∩ searches (screen n) =
      (masks n).image (figure (screen n)) := by
  rw [masks_eq_fiber (full_sides hn)]
  ext f
  rw [mem_inter]
  constructor
  · rintro ⟨hf,hr⟩
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hf
    exact mem_image.mpr ⟨A,mem_filter.mpr ⟨ha,(figure_search_iff ha).mp hr⟩,rfl⟩
  · intro h
    obtain ⟨A,ha,rfl⟩ := mem_image.mp h
    obtain ⟨hs,e⟩ := mem_filter.mp ha
    exact ⟨mem_image_of_mem _ hs,(figure_search_iff hs).mpr e⟩

theorem card_figure_searches (hn : ∀ i, 1 ≤ n i) :
    (figures (axes ι) (screen n) ∩ searches (screen n)).card = H 2 n := by
  have sub : masks n ⊆ shapes (axes ι) (screen n) := by
    rw [masks_eq_fiber (full_sides hn)]
    exact filter_subset _ _
  rw [figure_searches hn,card_image_of_injOn]
  · simp [H]
  intro A ha P hp e
  obtain ⟨v,hv⟩ := (mem_shapes.mp (sub ha)).2.2
  have hmem : shift A v ∈ figure (screen n) A := mem_image_of_mem _ hv
  exact figure_inter (sub ha) (sub hp) hmem (e ▸ hmem)

theorem rectangle_good (n : ι → ℤ) :
    (dictionaries (axes ι) (screen n) ∩ searches (screen n)).card =
      ∑ A ∈ shapes (axes ι) (screen n), 2^((hull A).card - A.card) := by
  rw [good_eq,window_count_good (axes ι)]
  apply sum_congr rfl
  intro A ha
  obtain ⟨ne,_,hf⟩ := mem_shapes.mp ha
  rw [double_fits ne hf]

end Grid.Classes

