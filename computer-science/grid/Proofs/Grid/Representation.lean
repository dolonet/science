import Grid.Layers
/-! Passing from layer counts to the actual number of representable searches. -/
namespace Grid
open Finset Estimates
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n x : ι → ℤ} {i j : ι} {D : Finset (ι → ℤ)}

def hullWeight (n : ι → ℤ) (D : Finset (ι → ℤ)) :=
  weight 1 2 (3^(box n).card) (hull D) D

theorem good_mass (n : ι → ℤ) :
    ((good (screen n)).card : ℚ) / 3^volume n =
      ∑ D ∈ shapes (axes ι) (screen n), hullWeight n D := by
  rw [window_count_good (axes ι),Nat.cast_sum,sum_div]
  refine sum_congr rfl fun D hd => ?_
  obtain ⟨hne,_,hf⟩ := mem_shapes.mp hd
  rw [double_fits hne hf,hullWeight,weight,box_card,one_pow,one_mul]
  push_cast
  rfl

theorem black_mono {U V : Finset (ι → ℤ)} (hs : U ⊆ V) (n : ι → ℤ) (D : Finset (ι → ℤ)) :
    weight 1 2 (3^(box n).card) U D ≤ weight 1 2 (3^(box n).card) V D := by
  simp only [weight,one_pow,one_mul]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right (card_le_card hs) D.card))
    (by positivity)

theorem sandwich {α : Type} [DecidableEq α] {S T E : Finset α} {w v p : α → ℚ}
    (hs : S ⊆ T) (hw : ∀ D, 0 ≤ w D) (hv : ∀ D, 0 ≤ v D) (hp : ∀ D, 0 ≤ p D)
    (hwv : ∀ D ∈ S, w D ≤ v D) (hvp : ∀ D ∈ T, v D ≤ p D)
    (he : ∀ D ∈ T, D ∉ E → D ∈ S ∧ w D = v D) :
    0 ≤ (∑ D ∈ T, v D) - ∑ D ∈ S, w D ∧
    (∑ D ∈ T, v D) - ∑ D ∈ S, w D ≤ ∑ D ∈ E, p D := by
  constructor
  · exact sub_nonneg.mpr ((sum_le_sum hwv).trans
      (sum_le_sum_of_subset_of_nonneg hs (fun D _ _ => hv D)))
  · have h₁ : ∑ D ∈ T \ E, v D ≤ ∑ D ∈ S, w D := by
      have h : T \ E ⊆ S := fun D hd => (he D (mem_sdiff.mp hd).1 (mem_sdiff.mp hd).2).1
      refine le_trans (sum_le_sum (g:=w) ?_) (sum_le_sum_of_subset_of_nonneg h (fun D _ _ => hw D))
      intro D hd
      exact (he D (mem_sdiff.mp hd).1 (mem_sdiff.mp hd).2).2.ge
    have h₂ : ∑ D ∈ T ∩ E, v D ≤ ∑ D ∈ E, p D :=
      (sum_le_sum (fun D hd => hvp D (mem_inter.mp hd).1)).trans
        (sum_le_sum_of_subset_of_nonneg (inter_subset_right ..) (fun D _ _ => hp D))
    have e : T \ (T ∩ E) = T \ E := by ext; simp
    have hu := sum_sdiff (f:=v) (inter_subset_left T E)
    rw [e] at hu
    rw [← hu]
    linarith only [h₁,h₂]

theorem two_errors {α : Type} [DecidableEq α] {S T : Finset α} {p : α → ℚ} {b : ℚ}
    (hp : ∀ D, 0 ≤ p D) (hs : ∑ D ∈ S, p D ≤ b) (ht : ∑ D ∈ T, p D ≤ b) :
    ∑ D ∈ S ∪ T, p D ≤ 2*b := by
  have he := sum_union_inter (s₁:=S) (s₂:=T) (f:=p)
  have := sum_nonneg (s:=S ∩ T) (f:=p) (fun D _ => hp D)
  linarith only [he,this,hs,ht]


theorem both_black (hn : ∀ j, 1 ≤ n j) {s : ℕ} (hN : (n i).toNat = s+1) :
    let G := ((good (screen n)).card : ℚ) / 3^volume n
    0 ≤ twoLayers s (mu (area n i)) (rho (area n i)) - G ∧
    twoLayers s (mu (area n i)) (rho (area n i)) - G ≤
      2 * faceBudget (n i).toNat (activeAxes n i).card beta := by
  let w := weight 1 2 (3^(box n).card) (box n)
  have hw : ∀ D, 0 ≤ w D := wt_nonneg zero_le_one (by norm_num) (by positivity) _
  have hu : n-1 ∈ box n := by
    apply mem_box.mpr
    intro k
    simp only [Pi.sub_apply,Pi.one_apply]; have := hn k; omega
  have hb (x : ι → ℤ) (hx : x ∈ box n) :
      ∑ D ∈ escaped n i x, w D ≤ faceBudget (n i).toNat (activeAxes n i).card beta := by
    simpa only [w,show (1:ℚ)+2 = 3 by norm_num,beta] using
      escaped_mass hn i hx zero_lt_one (by norm_num : (0:ℚ) ≤ 2)
  have hs : shapes (axes ι) (screen n) ⊆ firstLayer n i := fun _ h => lower_hit h i
  have hc := sandwich (w:=hullWeight n) (v:=slabWeight n i)
    (E:=escaped n i 0 ∪ escaped n i (n-1)) hs
    (fun D => wt_nonneg zero_le_one (by norm_num) (by positivity) _ _)
    (fun D => wt_nonneg zero_le_one (by norm_num) (by positivity) _ _) hw
    (fun D h => black_mono (slab_hull (hs h)) n D)
    (fun D h => black_mono (slab_subset h) n D) (by
      intro D hd he
      simp only [mem_union,not_or] at he
      obtain ⟨hm,eq⟩ := slab_full hn hd he.1 he.2
      exact ⟨hm,by rw [hullWeight,slabWeight,eq]⟩)
  dsimp only
  rw [good_mass,← slab_total hn hN]
  exact ⟨hc.1,hc.2.trans (two_errors hw (hb 0 (zero_box hn)) (hb _ hu))⟩

theorem theorem12_good (hn : ∀ j, 1 ≤ n j) (i : ι) (hN : 2 ≤ (n i).toNat) :
    |((good (screen n)).card : ℚ) / 3^volume n -
      (1-rho (area n i))^2 / (1-mu (area n i))| ≤ 2*beta^(n i).toNat := by
  obtain ⟨s,e⟩ := Nat.exists_eq_succ_of_ne_zero (show (n i).toNat ≠ 0 by omega)
  have ht : 1 ≤ area n i := area_pos (mem_screen.mpr fun j => ⟨hn j, le_rfl⟩) i
  obtain ⟨hm,_⟩ := muBounds ht
  obtain ⟨hmr,hr⟩ := rhoBounds ht
  have hg := twoLayers_error s hm.le hmr hr
  have hb := faceBudget_le hN (activeAxes n i).card betaPos.le le_rfl
  have hc := both_black hn e
  change (n i).toNat = s+1 at e
  rw [← e] at hg
  rw [abs_le]
  constructor <;> linarith only [hc.1,hc.2,hb,hg.1,hg.2,pow_nonneg betaPos.le (n i).toNat]

end Grid
