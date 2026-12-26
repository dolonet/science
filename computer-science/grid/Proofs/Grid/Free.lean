import Grid.ScreenEvents
import Grid.EstimatesPartial
/-! Full searches that are representable but whose black support does
not span the whole screen. -/
namespace Grid
open Finset Estimates
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n x : ι → ℤ} {i j : ι} {D : Finset (ι → ℤ)}

def partialShape (n : ι → ℤ) (i : ι) :=
  (shapes (axes ι) (screen n)).filter (fun D => sides D i < n i)

theorem partial_hull (hd : D ∈ partialShape n i) : hull D ⊆ box (shorten n i) := by
  obtain ⟨hs,hi⟩ := mem_filter.mp hd
  rw [shape_hull hs]
  intro x hx
  apply mem_box.mpr
  intro j
  have he := mem_box.mp hx j
  by_cases e : j = i
  · subst j; rw [shorten_same]; omega
  · rw [shorten_ne _ e]
    exact ⟨he.1,he.2.trans_le (mem_screen.mp (shape_bounds hs) j).2⟩

theorem upper_mass (hn : ∀ i, 1 ≤ n i) (i : ι) :
    ∑ D ∈ partialShape n i, hullWeight n D ≤ mu (area n i) := by
  let w := weight 1 2 (3^(box n).card) (box (shorten n i))
  have hs : partialShape n i ⊆ (box (shorten n i)).powerset := by
    intro D hd
    exact mem_powerset.mpr ((subset_hull (mem_shapes.mp (mem_filter.mp hd).1).1).trans
      (partial_hull hd))
  refine (sum_le_sum (g:=w) (fun D hd => black_mono (partial_hull hd) n D)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg hs (fun D _ _ =>
    wt_nonneg zero_le_one (by norm_num) (by positivity) _ _)).trans ?_
  dsimp only [w]
  rw [wt_total,box_card,box_card,show (1:ℚ)+2 = 3 by norm_num,
    scale_by_loss (shorten_volume hn i),div_self (by positivity),one_mul]
  exact le_rfl

theorem upper_cover (n : ι → ℤ) :
    shapes (axes ι) (screen n) \ masks n ⊆ univ.biUnion (partialShape n) := by
  intro D hd
  obtain ⟨hs,hm⟩ := mem_sdiff.mp hd
  by_contra hf
  apply hm
  obtain ⟨he,hl,_⟩ := mem_shapes.mp hs
  refine masks_iff.mpr ⟨he,hl,?_⟩
  funext i
  refine le_antisymm (mem_screen.mp (shape_bounds hs) i).2 (not_lt.mp fun hi => ?_)
  exact hf (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hs,hi⟩⟩)

theorem upper_free (hn : ∀ j, 1 ≤ n j) (l : ι) (hl : ∀ j, n j ≤ n l) :
    0 ≤ (counts n).g - gx n ∧ (counts n).g - gx n ≤ Fintype.card ι * mu (area n l) := by
  have hs : masks n ⊆ shapes (axes ι) (screen n) := by
    rw [masks_eq_fiber (mem_screen.mpr fun j => ⟨hn j, le_rfl⟩)]
    exact filter_subset _ _
  have hw : ∀ D, 0 ≤ hullWeight n D := fun D =>
    wt_nonneg zero_le_one (by norm_num) (by positivity) _ _
  simp only [counts,good_mass,gx_hull,← sum_sdiff_eq_sub hs]
  refine ⟨sum_nonneg (fun D _ => hw D),?_⟩
  refine (sum_le_sum_of_subset_of_nonneg (upper_cover n) (fun D _ _ => hw D)).trans
    ((weighted_union _ _ _ hw).trans ?_)
  rw [← card_univ,← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun i _ => (upper_mass hn i).trans ?_
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (area_le hn (hl i))

theorem class_counts (n : ι → ℤ) :
    0 ≤ (counts n).g ∧ (counts n).g ≤ (counts n).a ∧ (counts n).a ≤ (counts n).r := by
  have hg : good (screen n) ⊆ fullSearches (screen n) := by
    intro f hf
    obtain ⟨⟨A,B,T,h,rfl⟩,hd⟩ := mem_good.mp hf
    exact mem_full.mpr ⟨A,B,T,h,rfl,((theorem4 (axes ι) h).mp hd).2.1⟩
  have hr : fullSearches (screen n) ⊆ searches (screen n) := by
    intro f hf
    obtain ⟨A,B,T,h,e,_⟩ := mem_full.mp hf
    exact mem_searches.mpr ⟨A,B,T,h,e⟩
  dsimp only [counts]
  exact ⟨by positivity,div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hg)) (by positivity),
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hr)) (by positivity)⟩

theorem corner (hn : ∀ j, 1 ≤ n j) : 2/3 ≤ (counts n).a := by
  let w := weight 2 1 (3^(box n).card) (box n)
  have he := wt_hit_ratio 2 1 (by norm_num) (singleton_subset_iff.mpr (zero_box hn))
  rw [card_singleton,pow_one,show (2:ℚ)+1 = 3 by norm_num,show (1:ℚ)-1/3 = 2/3 by norm_num] at he
  have hs : hit (box n) {0} ⊆ shapes (axes ι) (screen n) := by
    intro D hd
    obtain ⟨hs,x,hx,h⟩ := mem_hit.mp hd
    have e := mem_singleton.mp h
    subst x
    exact hit_shape ⟨0,hx⟩ (fun j => mem_hit.mpr ⟨hs,0,hx,mem_filter.mpr ⟨hs hx,rfl⟩⟩) hs
  have e : (counts n).a = ∑ D ∈ shapes (axes ι) (screen n), w D := by
    simp [counts,window_count_full (axes ι),w,weight,box_card,sum_div]
  rw [e,← he]
  exact sum_le_sum_of_subset_of_nonneg hs (fun D _ _ =>
    wt_nonneg (by norm_num) zero_le_one (by positivity) _ _)

end Grid
