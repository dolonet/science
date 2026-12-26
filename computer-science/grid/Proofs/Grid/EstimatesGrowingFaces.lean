import Grid.EstimatesMaskLoss
import Grid.Uniform

/-! # Appendix C.2. Face losses without a dimension hypothesis -/

namespace Grid.Estimates
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ι → ℤ}

def nonunit (n : ι → ℤ) := univ.filter (fun i => 1 < n i)

theorem nonunit_card (hn : ∀ i, 1 ≤ n i) : (nonunit n).card ≤ volume n := by
  have hs : (nonunit n).image (shorten n) ⊆ screen n := by
    intro h hh
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    exact (shorten_mem hn i).mpr (mem_filter.mp hi).2
  have hc := card_le_card hs
  rwa [screen_card, card_image_of_injOn ((shorten_injective n).injOn _)] at hc

theorem active_cover (hn : ∀ i, 1 ≤ n i) (l : ι) (hN : 2 ≤ (n l).toNat) :
    (box n).powerset \ masks n ⊆ (nonunit n).biUnion
      (fun i => missedMasks n i 0 ∪ missedMasks n i (n i-1)) := by
  intro D hD
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mask_cover n l hD)
  by_cases hu : 1 < n i
  · exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hu⟩,hi⟩
  have he : n i = 1 := le_antisymm (not_lt.mp hu) (hn i)
  have he' : box n = face0 n i 0 := by
    apply Subset.antisymm _ (face0_sub ..)
    intro x hx
    have := mem_box.mp hx i
    exact mem_filter.mpr ⟨hx,by omega⟩
  have hD' : D = ∅ := by
    simpa [he,missedMasks,← he'] using hi
  have hl : 1 < n l := by exact Int.lt_toNat.mp hN
  subst D
  exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩,mem_union.mpr
    (Or.inl (mem_powerset.mpr (empty_subset _)))⟩

theorem active_loss (hn : ∀ i, 1 ≤ n i) (l : ι)
    (hl : ∀ i, n i ≤ n l) (hN : 2 ≤ (n l).toNat)
    {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a+b) (hz : b/(a+b) ≤ beta) :
    1 - (∑ D ∈ masks n, Grid.weight a b ((a+b)^volume n) (box n) D)
      ≤ 2*(volume n:ℚ)*rho (area n l) := by
  have hc := mask_loss_from_cover hn (nonunit n) (active_cover hn l hN) ha hb h
  apply hc.2.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hu := sum_le_card_nsmul (nonunit n) (fun i => (b/(a+b))^area n i) (rho (area n l)) (by
    intro i _
    exact (pow_le_pow_left (by positivity) hz _).trans
      (pow_le_pow_of_le_one betaPos.le betaLt.le (area_le hn (hl i))))
  rw [nsmul_eq_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast nonunit_card hn)
    (pow_nonneg betaPos.le _))

theorem active_v (hn : ∀ i, 1 ≤ n i) (l : ι)
    (hl : ∀ i, n i ≤ n l) (hN : 2 ≤ (n l).toNat) :
    1 - (counts n).v ≤ 2*(volume n:ℚ)*rho (area n l) := by
  have hu := active_loss hn l hl hN (by norm_num : (0:ℚ) ≤ 1) (by norm_num : (0:ℚ) ≤ 1)
    (by norm_num) (by norm_num [beta])
  have hs : H 2 n ≤ (figures (axes ι) (screen n)).card := by
    rw [theorem10_figures]
    exact single_le_sum (f:=H 2) (fun _ _ => Nat.zero_le _)
      (mem_screen.mpr fun i => ⟨hn i,le_rfl⟩)
  have hd := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr hs)
    (by positivity : 0 ≤ (2:ℚ)^volume n)
  apply le_trans (sub_le_sub_left hd 1)
  norm_num [H,Grid.weight,← sum_div] at hu ⊢
  exact hu

theorem active_g (hn : ∀ i, 1 ≤ n i) (l : ι)
    (hl : ∀ i, n i ≤ n l) (hN : 2 ≤ (n l).toNat) :
    1 - (counts n).g ≤ 2*(volume n:ℚ)*rho (area n l) := by
  have hu := active_loss hn l hl hN (by norm_num : (0:ℚ) ≤ 1) (by norm_num : (0:ℚ) ≤ 2)
    (by norm_num) (by norm_num [beta])
  have hs : spanningBlack n ≤ (good (screen n)).card := by
    rw [theorem10_good]
    exact single_le_sum (f:=spanningBlack) (fun _ _ => Nat.zero_le _)
      (mem_screen.mpr fun i => ⟨hn i,le_rfl⟩)
  have hd := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr hs)
    (by positivity : 0 ≤ (3:ℚ)^volume n)
  apply le_trans (sub_le_sub_left hd 1)
  norm_num [spanningBlack,Grid.weight,box_card,← sum_div] at hu ⊢
  exact hu

theorem g_le_a_le_r (n : ι → ℤ) :
    (counts n).g ≤ (counts n).a ∧ (counts n).a ≤ (counts n).r := by
  have h1 : good (screen n) ⊆ fullSearches (screen n) := by
    intro f hf
    obtain ⟨⟨A,B,T,h,rfl⟩,hd⟩ := mem_good.mp hf
    exact mem_full.mpr ⟨_,_,_,h,rfl,((theorem4 (axes ι) h).mp hd).2.1⟩
  have h2 : fullSearches (screen n) ⊆ searches (screen n) := by
    intro f hf
    obtain ⟨A,B,T,h,rfl,_⟩ := mem_full.mp hf
    exact mem_searches.mpr ⟨_,_,_,h,rfl⟩
  exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card h1)) (by positivity),
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card h2)) (by positivity)⟩

end Grid.Estimates
