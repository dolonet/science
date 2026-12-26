import Grid.EstimatesGrowingFaces
import Grid.EstimatesLimits

/-! # Appendix C.2. Uniform quantitative estimates as the cross-section grows -/

namespace Grid.Estimates
open Finset Longitudinal
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ι → ℤ}

theorem box_total (hn : ∀ i, 1 ≤ n i) (l : ι) (hl : ∀ i, n i ≤ n l)
    (w : (ι → ℤ) → ℚ) (hw : ∀ h ∈ screen n, 0 ≤ w h ∧ w h ≤ 2*beta^(volume n-volume h))
    (hf : w n ≤ 1) :
    (∑ h ∈ screen n, w h) ≤ 1 + 2*(volume n:ℚ)*rho (area n l) := by
  have hh : n ∈ screen n := mem_screen.mpr fun i => ⟨hn i,le_rfl⟩
  rw [← add_sum_erase _ _ hh]
  apply add_le_add hf
  have he : ∀ h ∈ (screen n).erase n, w h ≤ 2*rho (area n l) := by
    intro h hh
    obtain ⟨he,hm⟩ := mem_erase.mp hh
    obtain ⟨j,_,hj⟩ := sub_shorten hm he
    have hu := volume_mono hj
    have hv := shorten_volume (n:=n) hn j
    have hf := area_le (n:=n) hn (hl j)
    exact (hw h hm).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one betaPos.le betaLt.le (show area n l ≤ volume n - volume h by omega))
      (by norm_num))
  apply le_trans (sum_le_card_nsmul _ _ _ he)
  rw [nsmul_eq_mul,← mul_assoc,mul_comm _ (2:ℚ),card_erase_of_mem hh,screen_card]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (by norm_num))
    (pow_nonneg betaPos.le _)

theorem search_weight_full (n : ι → ℤ) : searchWeight n n ≤ 1 := by
  have hc : H 2 (1:ι → ℤ) ≤ 1 := by
    have hs : masks (1:ι → ℤ) ⊆ subsets (box 1) := filter_subset _ _
    have hb := card_le_card hs
    rw [card_subsets,box_card] at hb
    simpa [H,volume] using hb
  rw [searchWeight,sub_self,zero_add]
  have hp := one_le_pow_of_one_le (by norm_num : (1:ℚ) ≤ 3) (volume n)
  apply le_trans (mul_le_of_le_one_left
    (div_nonneg (sub_nonneg.mpr hp) (by positivity))
    (show (H 2 (1:ι → ℤ):ℚ) ≤ 1 by exact_mod_cast hc))
  rw [div_le_one (by positivity)]
  linarith

structure Close (c : Counts) (b : ℚ) : Prop where
  v : |c.v-1| ≤ b
  i : |c.i-1| ≤ b
  a : |c.a-1| ≤ b
  r : |c.r-1| ≤ b
  g : |c.g-1| ≤ b

theorem Close.mono {c : Counts} {b b' : ℚ} (h : Close c b) (hb : b ≤ b') : Close c b' :=
  ⟨h.v.trans hb,h.i.trans hb,h.a.trans hb,h.r.trans hb,h.g.trans hb⟩

theorem close_grid {b : ℚ} (hn : ∀ i, 1 ≤ n i) (l : ι) (hN : 2 ≤ (n l).toNat)
    (hv : 1 - (counts n).v ≤ b) (hg : 1 - (counts n).g ≤ b)
    (hi : (counts n).i ≤ 1+b) (hr : (counts n).r ≤ 1+b) : Close (counts n) b := by
  obtain ⟨Ei,Er,H⟩ := theorem12 (n:=n) hn l hN
  have ht := area_pos (show n ∈ screen n from mem_screen.mpr fun i => ⟨hn i,le_rfl⟩) l
  have ha := H.full.2
  have hv' := H.figures.2
  have hm := (muBounds ht).1
  have hl := (lamBounds ht).1
  obtain ⟨hg',hr'⟩ := g_le_a_le_r n
  have hi' : 1 ≤ (counts n).i := by
    have hh : n ∈ screen n := mem_screen.mpr fun i => ⟨hn i,le_rfl⟩
    change 1 ≤ ((Grid.patches n).card:ℚ)/2^volume n
    rw [patch_total]
    apply le_trans _ (single_le_sum (f:=patchWeight n)
      (fun h hh => (patch_majorant n h hh).1) hh)
    rw [patchWeight,div_self (by positivity)]
  have hb : 0 ≤ b := by linarith only [hi,hi']
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [ha,hv',hm,hl,hg',hr',hv,hg,hi,hr,hi',hb]

theorem close_short (hn : ∀ i, 1 ≤ n i) (l : ι)
    (hl : ∀ i, n i ≤ n l) (hN : 2 ≤ (n l).toNat) :
    Close (counts n) (2*(volume n:ℚ)*rho (area n l)) := by
  apply close_grid hn l hN (active_v hn l hl hN) (active_g hn l hl hN)
  · change ((Grid.patches n).card:ℚ)/2^volume n ≤ _
    rw [patch_total]
    exact box_total hn l hl _ (patch_majorant n) (by rw [patchWeight,div_self (by positivity)])
  · change ((searches (screen n)).card:ℚ)/3^volume n ≤ _
    rw [search_total]
    exact box_total hn l hl _ (search_majorant n) (search_weight_full n)

theorem patch_upper {N t : ℕ} {c : Counts} {Ei Er : ℚ} (ht : 1 ≤ t)
    (h : Uniform N t c Ei Er) : c.i ≤ 1+2*lam t+20*beta^N := by
  obtain ⟨hl,hu⟩ := lamBounds ht
  rw [h.patches]
  apply add_le_add _ h.patchError.2.le
  rw [div_le_iff (by linarith : 0 < 1-lam t)]
  have he := mul_nonneg hl.le (show 0 ≤ 1-2*lam t by linarith)
  linarith only [he,pow_nonneg hl.le N]

theorem search_upper {N t : ℕ} {c : Counts} {Ei Er : ℚ} (ht : 1 ≤ t)
    (h : Uniform N t c Ei Er) : c.r ≤ 1+3*mu t+20*beta^N := by
  obtain ⟨hl,hu⟩ := muBounds ht
  have he : rMain t ≤ 1+3*mu t := by
    rw [rMain,div_le_iff (by linarith : 0 < 1-2*mu t)]
    nlinarith only [mul_nonneg hl.le (show 0 ≤ 1-3*mu t by linarith)]
  linarith only [he,(abs_le.mp (er_main ht h)).2]

theorem good_lower {N t : ℕ} {c : Counts} {Ei Er : ℚ} (ht : 1 ≤ t)
    (h : Uniform N t c Ei Er) : 1-c.g ≤ 2*rho t+2*beta^N := by
  obtain ⟨hl,hu⟩ := muBounds ht
  have he : (1-rho t)^2 ≤ (1-rho t)^2/(1-mu t) := by
    rw [le_div_iff (by linarith : 0 < 1-mu t)]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)
  linarith only [he,(abs_le.mp h.represented).1,sq_nonneg (rho t)]

theorem close_long (hn : ∀ i, 1 ≤ n i) (l : ι) (hN : 2 ≤ (n l).toNat)
    (htN : area n l ≤ (n l).toNat) : Close (counts n) (23*rho (area n l)) := by
  have ht := area_pos (show n ∈ screen n from mem_screen.mpr fun i => ⟨hn i,le_rfl⟩) l
  obtain ⟨_,_,u⟩ := theorem12 (n:=n) hn l hN
  have hl (t : ℕ) : lam t ≤ rho t :=
    pow_le_pow_left (by norm_num) (by norm_num [beta]) _
  have hb : beta^(n l).toNat ≤ rho (area n l) :=
    pow_le_pow_of_le_one betaPos.le betaLt.le htN
  have hv : (1/2:ℚ)^(n l).toNat ≤ rho (area n l) := (hl _).trans hb
  have hm := (rhoBounds ht).1
  have hp : 0 ≤ rho (area n l) := pow_nonneg betaPos.le _
  apply close_grid hn l hN
  · linarith only [hl (area n l),hv,hp,u.figures.1]
  · linarith only [good_lower ht u,hb,hp]
  · linarith only [patch_upper ht u,hl (area n l),hb,hp]
  · linarith only [search_upper ht u,hm,hb]

/-- Quantitative version of C.2. The constant is independent of the
number of dimensions, including any number of unit axes. -/
theorem close_rectangle (hn : ∀ i, 1 ≤ n i) (l : ι) (hl : ∀ i, n i ≤ n l)
    (hN : 2 ≤ (n l).toNat) :
    Close (counts n) (23*(area n l:ℚ)^2*rho (area n l)) := by
  have ht := area_pos (show n ∈ screen n from mem_screen.mpr fun i => ⟨hn i,le_rfl⟩) l
  have hp : 0 ≤ rho (area n l) := pow_nonneg betaPos.le _
  by_cases he : area n l ≤ (n l).toNat
  · apply (close_long hn l hN he).mono
    apply mul_le_mul_of_nonneg_right _ hp
    have hu : (1:ℚ) ≤ area n l := by exact_mod_cast ht
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow_of_one_le hu _)
  · apply (close_short hn l hl hN).mono
    have hu : volume n ≤ (area n l)^2 := by
      rw [← area_volume n l,sq]
      exact Nat.mul_le_mul_right _ (by omega)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by norm_num) (by exact_mod_cast hu) (by positivity) (by norm_num)) hp

end Grid.Estimates
