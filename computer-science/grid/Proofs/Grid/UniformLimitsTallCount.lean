import Grid.UniformLimitsMass
import Grid.UniformLimitsCorrections

/-! The leading term for the number of searches with two or more positions
in rectangles with at least one side of length three. -/
namespace Grid.Estimates
open Finset Longitudinal
variable {d : ℕ} {n : Fin d → ℤ}

private theorem zero_span_weight (n : Fin d → ℤ) (l : Fin d) :
    searchWeight n n = 1 - mu (volume n) := by
  have he : n-n+1 = rod l 0 := by
    funext j
    simp [rod,Pi.one_apply]
  rw [searchWeight,he,H_endpoints,endpoints,one_mul,sub_div,div_self (by positivity)]
  simp [mu,div_pow]

private theorem unit_span_weight (hn : ∀ i, 1 ≤ n i) (j : Fin d) (hj : 1 < n j) :
    searchWeight n (shorten n j) = mu (area n j)-mu (volume n) := by
  have he : n-shorten n j+1 = rod j 1 := by
    funext k
    by_cases hk : k = j
    · subst k
      rw [Pi.add_apply,Pi.sub_apply,Pi.one_apply,shorten_same]
      simp [rod]
    · simp [shorten_ne n hk,rod,hk]
  have hh := (shorten_mem hn j).mpr hj
  have ha : volume (shorten n j) + area n j = volume n := shorten_volume hn j
  rw [searchWeight,he,H_endpoints,show endpoints 1 = 1 by rfl,one_mul,sub_div,
    power_ratio 3 (by norm_num) (volume_le hh),
    show volume n - volume (shorten n j) = area n j by omega]
  simp [mu,div_pow]

def nonsimpleBoxes (n : Fin d → ℤ) :=
  ((screen n).erase n) \ univ.image (shorten n)

theorem multiple_mass_split (hn : ∀ i, 2 ≤ n i) (l : Fin d) :
    (counts n).r-1+mu (volume n) =
      faceSum (area n) (1/3) - d*mu (volume n) +
        ∑ h ∈ nonsimpleBoxes n, searchWeight n h := by
  let r := (screen n).erase n
  let s := univ.image (shorten n)
  have hn' : ∀ i, 1 ≤ n i := fun i => (by decide : (1:ℤ) ≤ 2).trans (hn i)
  have hbox : n ∈ screen n := mem_screen.mpr fun i => ⟨hn' i,le_rfl⟩
  have hsub : s ⊆ r := by
    intro h hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    refine mem_erase.mpr ⟨?_,(shorten_mem hn' i).mpr (by have := hn i; omega)⟩
    intro he
    have := congrFun he i
    rw [shorten_same] at this
    omega
  have hs : (∑ h ∈ s, searchWeight n h) = faceSum (area n) (1/3) - d*mu (volume n) := by
    dsimp only [s]
    rw [sum_image (fun _ _ _ _ e => shorten_injective n e)]
    have he : (∑ j, searchWeight n (shorten n j)) =
        ∑ j : Fin d, (mu (area n j)-mu (volume n)) :=
      sum_congr rfl fun j _ => unit_span_weight hn' j (by have := hn j; omega)
    rw [he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl
  change ((searches (screen n)).card:ℚ)/3^volume n-1+_ = _
  rw [search_total,← add_sum_erase _ _ hbox,zero_span_weight _ l]
  change 1 - mu (volume n) + (∑ h ∈ r, searchWeight n h) - 1 + mu (volume n) =
      _ + ∑ h ∈ r \ s, searchWeight n h
  rw [← sum_sdiff (f:=searchWeight n) hsub,hs]
  ring

theorem nonsimple_mass_bound (hn : ∀ i, 2 ≤ n i) (l : Fin d)
    (hl : ∀ i, n i ≤ n l) (hN : 3 ≤ (n l).toNat) :
    let t := area n l
    let e := exponent (n l).toNat t
    0 ≤ (∑ h ∈ nonsimpleBoxes n, searchWeight n h) ∧
    (∑ h ∈ nonsimpleBoxes n, searchWeight n h) ≤
      ((2:ℚ)^64*(2*(t:ℚ))^3)*mu e + 4*beta^((11*t+3)/4) := by
  let s := nonsimpleBoxes n
  have hmem {h : Fin d → ℤ} (hh : h ∈ s) :
      h ∈ screen n ∧ h ≠ n ∧ ∀ i, h ≠ shorten n i := by
    obtain ⟨hh,hno⟩ := mem_sdiff.mp hh
    obtain ⟨hne,hh⟩ := mem_erase.mp hh
    exact ⟨hh,hne,fun i he => hno (mem_image.mpr ⟨i,mem_univ i,he.symm⟩)⟩
  refine ⟨sum_nonneg (fun h hh => (search_majorant n h (hmem hh).1).1),?_⟩
  have hlo := low_span_mass hn l hl (s.filter (fun h => ¬7 ≤ totalSpan n h)) (by
    intro h hh
    obtain ⟨hh,hK⟩ := mem_filter.mp hh
    have he := hmem hh
    exact ⟨he.1,he.2.1,he.2.2,not_le.mp hK⟩)
  have hhi := high_span_mass l hl hN (s.filter (fun h => 7 ≤ totalSpan n h)) (by
    intro h hh
    obtain ⟨hh,hK⟩ := mem_filter.mp hh
    exact ⟨(hmem hh).1,hK⟩)
  change (∑ h ∈ s, searchWeight n h) ≤ _
  rw [← sum_filter_add_sum_filter_not s (fun h => 7 ≤ totalSpan n h)]
  exact (add_le_add hhi.le hlo).trans_eq (add_comm _ _)

/-- Finite varying-dimension estimate. The two error terms come from the
bounded total-span range and from the loss tail, respectively. -/
theorem tall_count_error (hn : ∀ i, 2 ≤ n i) (l : Fin d)
    (hl : ∀ i, n i ≤ n l) (hN : 3 ≤ (n l).toNat) :
    let t := area n l
    let e := exponent (n l).toNat t
    |(counts n).r-1+mu (volume n)-faceSum (area n) (1/3)| ≤
      d*mu (volume n) + ((2:ℚ)^64*(2*(t:ℚ))^3)*mu e + 4*beta^((11*t+3)/4) := by
  dsimp only
  rw [multiple_mass_split hn l,abs_le]
  obtain ⟨h0,h1⟩ := nonsimple_mass_bound hn l hl hN
  have hmu : 0 ≤ (d:ℚ)*mu (volume n) := by unfold mu; positivity
  have he : 0 ≤ ((2:ℚ)^64*(2*(area n l:ℚ))^3)*mu (exponent (n l).toNat (area n l)) +
      4*beta^((11*area n l+3)/4) := h0.trans h1
  exact ⟨by linarith only [h0,he], by linarith only [h1,hmu]⟩

end Grid.Estimates
