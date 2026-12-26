import Grid.UniformLimitsGeometry
import Grid.LossWindowCounts

/-! The dual search count is partitioned into zero span, unit span,
and the two total-span ranges used for the error. -/
namespace Grid.Estimates
open Finset Longitudinal
variable {d : ℕ} {n h : Fin d → ℤ}

private theorem normalized_weight_le (hh : h ∈ screen n) :
    searchWeight n h ≤ (2:ℚ)^volume (n-h+1) * mu (volume n-volume h) := by
  have hc : (H 2 (n-h+1) : ℚ) ≤ 2^volume (n-h+1) := by exact_mod_cast H2_bound (n-h+1)
  have he : (0:ℚ) ≤ ((3:ℚ)^volume h-1)/3^volume n := by
    exact div_nonneg (sub_nonneg.mpr (one_le_pow_of_one_le (by norm_num) _)) (by positivity)
  rw [mu,← power_ratio 3 (by norm_num) (volume_le hh)]
  exact mul_le_mul hc (div_le_div_of_nonneg_right (sub_le_self _ (by norm_num)) (by positivity))
    he (by positivity)

theorem low_span_mass (hn : ∀ i, 2 ≤ n i) (l : Fin d) (hl : ∀ i, n i ≤ n l)
    (s : Finset (Fin d → ℤ))
    (hs : ∀ h ∈ s, h ∈ screen n ∧ h ≠ n ∧ (∀ i, h ≠ shorten n i) ∧ totalSpan n h < 7) :
    (∑ h ∈ s, searchWeight n h) ≤
      ((2:ℚ)^64*(2*(area n l:ℚ))^3)*mu (exponent (n l).toNat (area n l)) := by
  let e := exponent (n l).toNat (area n l)
  have hcard : s.card ≤ (2*area n l)^3 := by
    let B := Fintype.piFinset (fun _ : Fin d => range 7)
    have hsub : s.image (deficits n) ⊆ B := by
      intro k hk
      obtain ⟨h,hh,rfl⟩ := mem_image.mp hk
      exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr
        ((deficit_bound i).trans_lt (hs h hh).2.2.2)
    have hc := card_le_card hsub
    rw [card_image_of_injOn] at hc
    · have hB : B.card = 7^d := by simp [B,Fintype.card_piFinset]
      rw [hB] at hc
      calc
        s.card ≤ 7^d := hc
        _ ≤ 8^d := Nat.pow_le_pow_left (by decide : 7 ≤ 8) d
        _ = (2^d)^3 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
        _ ≤ _ := Nat.pow_le_pow_left (dimension_le_width hn l) 3
    · intro u hu v hv e
      rw [← recover_deficits (hs u hu).1,← recover_deficits (hs v hv).1,e]
  have hw : ∀ h ∈ s, searchWeight n h ≤ (2:ℚ)^64 * mu e := by
    intro h hh
    obtain ⟨hh,hne,hshort,hK⟩ := hs h hh
    have hvol : volume (n-h+1) ≤ 64 := (volume_place_span hh).trans
      ((pow_le_pow_right (by decide) (show totalSpan n h ≤ 6 by omega)).trans (by decide))
    have hδ := double_loss (fun j => (by decide : (1:ℤ) ≤ 2).trans (hn j)) l hl hh hne hshort
    exact (normalized_weight_le hh).trans
      (mul_le_mul (pow_le_pow_right (by norm_num) hvol)
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hδ) (by unfold mu; positivity)
        (by positivity))
  apply le_trans (sum_le_card_nsmul s _ _ hw)
  rw [nsmul_eq_mul]
  have hc : (s.card:ℚ) ≤ (2*(area n l:ℚ))^3 := by exact_mod_cast hcard
  calc
    _ ≤ (2*(area n l:ℚ))^3 * ((2:ℚ)^64 * mu e) :=
      mul_le_mul_of_nonneg_right hc (by unfold mu; positivity)
    _ = _ := by ring


private noncomputable def cellOrder (d : ℕ) : LinearOrder (Fin d → ℤ) :=
  inferInstanceAs (LinearOrder (Lex (Fin d → ℤ)))

private theorem cellOrder_add (d : ℕ) :
    ∀ x y v : Fin d → ℤ, (cellOrder d).lt x y → (cellOrder d).lt (x+v) (y+v) := by
  intro x y v h
  change Pi.Lex (· < ·) (fun {_} => (· < ·)) x y at h
  change Pi.Lex (· < ·) (fun {_} => (· < ·)) (x+v) (y+v)
  obtain ⟨j,hj,hxy⟩ := h
  exact ⟨j,fun k hk => congrArg (· + v k) (hj k hk),add_lt_add_right hxy (v j)⟩

theorem box_family_tail (s : Finset (Fin d → ℤ)) (hs : s ⊆ screen n) {m : ℕ}
    (hm : ∀ h ∈ s, m ≤ volume n - volume h) :
    (∑ h ∈ s, searchWeight n h) < 4*beta^m := by
  let U := s.biUnion (fun h => masks (n-h+1))
  have hshape {h : Fin d → ℤ} {T : Finset (Fin d → ℤ)} (hh : h ∈ s)
      (ht : T ∈ masks (n-h+1)) :
      T ∈ shapes (axes (Fin d)) (screen n) ∧ (fits (screen n) T).card = volume h := by
    have hdual := dual_mem (hs hh)
    refine ⟨?_, ?_⟩
    · revert ht
      rw [masks_eq_fiber hdual]
      exact fun he => (mem_filter.mp he).1
    · rw [fits_card hdual ht,places,dual_twice]
  have hsub : U ⊆ shapes (axes (Fin d)) (screen n) := by
    intro T ht
    obtain ⟨h,hh,ht⟩ := mem_biUnion.mp ht
    exact (hshape hh ht).1
  have hδ : ∀ T ∈ U, m ≤ (screen n).card - (fits (screen n) T).card := by
    intro T ht
    obtain ⟨h,hh,ht⟩ := mem_biUnion.mp ht
    rw [screen_card,(hshape hh ht).2]
    exact hm h hh
  have hsum : (∑ T ∈ U, ((byStart (screen n) T).card:ℚ)/3^(screen n).card) =
      ∑ h ∈ s, searchWeight n h := by
    dsimp only [U]
    rw [sum_biUnion]
    · apply sum_congr rfl
      intro h hh
      rw [searchWeight,H,Nat.cast_sum,sum_mul]
      apply sum_congr rfl
      intro T ht
      rw [card_byStart (hshape hh ht).1,(hshape hh ht).2]
      rw [Nat.cast_sub (Nat.one_le_pow _ 3 (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
      simp [screen_card]
    intro h _ k _ hne
    apply disjoint_left.mpr
    intro T ht hu
    have e := (masks_iff.mp ht).2.2.symm.trans (masks_iff.mp hu).2.2
    have := congrArg (fun v => n-v+1) e
    simp only [dual_twice] at this
    exact hne this
  rw [← hsum]
  exact lossWindow_start_mass_lt (screen n) (axes (Fin d)) (cellOrder d)
    (cellOrder_add d) U hsub m hδ

theorem high_span_mass (l : Fin d) (hl : ∀ i, n i ≤ n l) (hN : 3 ≤ (n l).toNat)
    (s : Finset (Fin d → ℤ)) (hs : ∀ h ∈ s, h ∈ screen n ∧ 7 ≤ totalSpan n h) :
    (∑ h ∈ s, searchWeight n h) < 4*beta^((11*area n l + 3)/4) := by
  apply box_family_tail s (fun h hh => (hs h hh).1)
  intro h hh
  have hδ : 11*area n l ≤ 4*(volume n-volume h) :=
    high_span_loss l hl hN (hs h hh).1 (hs h hh).2
  omega

end Grid.Estimates
