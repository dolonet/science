import Grid.FaceMasks
import Grid.EstimatesDeletion

/-! # Appendix C.3. Weights of masks missing at least one face -/

namespace Grid.Estimates
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n h : ι → ℤ}

def missedMasks (n : ι → ℤ) (i : ι) (s : ℤ) :=
  (box n \ face0 n i s).powerset

theorem mask_subset (n : ι → ℤ) : masks n ⊆ (box n).powerset :=
  fun _ h => mem_powerset.mpr (mem_subsets.mp (mem_filter.mp h).1).2

theorem mask_cover (n : ι → ℤ) (l : ι) :
    (box n).powerset \ masks n ⊆ univ.biUnion
      (fun i => missedMasks n i 0 ∪ missedMasks n i (n i-1)) := by
  intro D hD
  obtain ⟨hb,hm⟩ := mem_sdiff.mp hD
  by_contra hf
  have hh : ∀ i, D ∈ hit (box n) (face0 n i 0) ∧ D ∈ hit (box n) (face0 n i (n i-1)) := by
    intro i
    exact ⟨mem_sdiff.mpr ⟨hb,fun h => hf
      (mem_biUnion.mpr ⟨i,mem_univ _,mem_union.mpr (Or.inl h)⟩)⟩,
      mem_sdiff.mpr ⟨hb,fun h => hf
        (mem_biUnion.mpr ⟨i,mem_univ _,mem_union.mpr (Or.inr h)⟩)⟩⟩
  obtain ⟨x,hx,_⟩ := (mem_hit.mp (hh l).1).2
  have hn : D.Nonempty := ⟨x,hx⟩
  apply hm
  refine masks_iff.mpr ⟨hn,?_,?_⟩
  · funext i
    obtain ⟨u,hu,heu⟩ := (mem_hit.mp (hh i).1).2
    have hu0 := (mem_filter.mp heu).2
    obtain ⟨⟨v,hv,hev⟩,hl⟩ := low_spec hn i
    have := (mem_box.mp (mem_powerset.mp hb hv) i).1
    have := hl u hu
    change low D i = 0
    omega
  · funext i
    obtain ⟨u,hu,heu⟩ := (mem_hit.mp (hh i).2).2
    have hu0 := (mem_filter.mp heu).2
    obtain ⟨⟨v,hv,hev⟩,hl⟩ := high_spec hn i
    have := (mem_box.mp (mem_powerset.mp hb hv) i).2
    have := hl u hu
    change high D i + 1 = n i
    omega

theorem mask_loss_from_cover (hn : ∀ i, 1 ≤ n i) (s : Finset ι)
    (hs : (box n).powerset \ masks n ⊆ s.biUnion
      (fun i => missedMasks n i 0 ∪ missedMasks n i (n i-1))) {a b : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a+b) :
    let M := ∑ D ∈ masks n, Grid.weight a b ((a+b)^volume n) (box n) D
    0 ≤ 1 - M ∧ 1 - M ≤ 2*∑ i ∈ s, (b/(a+b))^area n i := by
  let w := Grid.weight a b ((a+b)^volume n) (box n)
  let E := fun i => missedMasks n i 0 ∪ missedMasks n i (n i-1)
  have hw : ∀ D, 0 ≤ w D := wt_nonneg ha hb (pow_nonneg h.le _) _
  have ht : (∑ D ∈ (box n).powerset, w D) = 1 := by
    rw [wt_total,box_card,div_self (by positivity)]
  have he : 1 - (∑ D ∈ masks n, w D) = ∑ D ∈ (box n).powerset \ masks n, w D := by
    rw [sub_eq_iff_eq_add, sum_sdiff (mask_subset n), ht]
  change 0 ≤ 1 - (∑ D ∈ masks n, w D) ∧ _
  rw [he]
  refine ⟨sum_nonneg fun D _ => hw D,?_⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun D _ _ => hw D))
  apply (weighted_union _ E w hw).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hm : ∀ s, 0 ≤ s → s < n i →
      (∑ D ∈ missedMasks n i s, w D) = (b/(a+b))^area n i := by
    intro s h0 hN
    have he := wt_miss_ratio a b h (face0_sub n i s)
    rw [face0_card hn h0 hN,box_card] at he
    exact he
  have hi := hn i
  have hu := sum_union_inter (s₁:=missedMasks n i 0) (s₂:=missedMasks n i (n i-1)) (f:=w)
  rw [hm 0 le_rfl (by omega),hm (n i-1) (by omega) (by omega)] at hu
  have hp : 0 ≤ ∑ D ∈ missedMasks n i 0 ∩ missedMasks n i (n i-1), w D :=
    sum_nonneg fun D _ => hw D
  dsimp only [E]
  linarith only [hu,hp]

theorem mask_loss (hn : ∀ i, 1 ≤ n i) (l : ι) {a b : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a+b) :
    let M := ∑ D ∈ masks n, Grid.weight a b ((a+b)^volume n) (box n) D
    0 ≤ 1 - M ∧ 1 - M ≤ 2*∑ i, (b/(a+b))^area n i := by
  exact mask_loss_from_cover hn _ (mask_cover n l) ha hb h

theorem H_bound (h : ι → ℤ) (c : ℕ) (hc : 1 ≤ c) : H c h ≤ c^volume h := by
  have ht := sum_pow_mul_eq_add_pow (c-1) 1 (box h)
  simp only [one_pow,mul_one,box_card,Nat.sub_add_cancel hc] at ht
  rw [← ht]
  exact sum_le_sum_of_subset_of_nonneg (mask_subset h) (fun _ _ _ => Nat.zero_le _)

theorem H_loss (hn : ∀ i, 1 ≤ n i) (l : ι) :
    0 ≤ 1 - (H 3 n:ℚ)/3^volume n ∧
    1 - (H 3 n:ℚ)/3^volume n ≤ 2*∑ i, (1/3:ℚ)^area n i := by
  have h := mask_loss hn l (by norm_num : (0:ℚ) ≤ 2) (by norm_num : (0:ℚ) ≤ 1) (by norm_num)
  norm_num [H,Grid.weight,← sum_div] at h ⊢
  exact h

theorem spanning_loss (hn : ∀ i, 1 ≤ n i) (l : ι) :
    0 ≤ 1 - (spanningBlack n:ℚ)/3^volume n ∧
    1 - (spanningBlack n:ℚ)/3^volume n ≤ 2*∑ i, beta^area n i := by
  have h := mask_loss hn l (by norm_num : (0:ℚ) ≤ 1) (by norm_num : (0:ℚ) ≤ 2) (by norm_num)
  norm_num [spanningBlack,Grid.weight,box_card,← sum_div,beta] at h ⊢
  exact h

end Grid.Estimates
