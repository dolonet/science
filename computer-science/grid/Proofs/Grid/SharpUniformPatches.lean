import Grid.Residual
import Grid.EstimatesDeletion

/-! The transverse patch contribution is bounded using fibers indexed by
cross-section deficit and longitudinal deficit. -/
namespace Grid.Estimates
open Finset

private theorem patchSum {N : ℕ} (hN : 2 ≤ N) (t : ℕ) :
    (∑ a ∈ range t, ∑ j ∈ range N, ((a:ℚ)+1)*(1/2:ℚ)^(N*(a+1)+j))
      < 4*beta^N := by
  let z : ℚ := 1/2
  let x := z^N
  have zp : 0 < z := by norm_num [z]
  have z1 : z < 1 := by norm_num [z]
  have xp : 0 < x := pow_pos zp _
  have hx : x ≤ 1/4 :=
    (pow_le_pow_of_le_one zp.le z1.le hN).trans (by norm_num [z])
  have hx1 : x < 1 := by linarith
  have hzsum : (∑ j ∈ range N, z^j) ≤ 2 := by
    rw [patches z1, div_le_iff (by linarith : 0 < 1-z)]
    dsimp [z]
    linarith
  change (∑ a ∈ range t, ∑ j ∈ range N, ((a:ℚ)+1)*z^(N*(a+1)+j)) < _
  calc
    _ ≤ ∑ a ∈ range t, 2*x*(((a:ℚ)+1)*x^a) := by
      apply sum_le_sum
      intro a _
      simp_rw [pow_add, ← mul_assoc, ← mul_sum]
      have h := mul_le_mul_of_nonneg_left hzsum
        (show 0 ≤ ((a:ℚ)+1)*z^(N*(a+1)) from
         mul_nonneg (by positivity) (pow_nonneg zp.le _))
      rw [pow_mul, pow_succ] at h
      change ((a:ℚ)+1)*(x^a*x)*(∑ j ∈ range N, z^j) ≤ _ at h
      rw [pow_mul, pow_succ]
      change ((a:ℚ)+1)*(x^a*x)*(∑ j ∈ range N, z^j) ≤ _
      linarith only [h]
    _ ≤ 2*x * (1/(1-x)^2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (triangular_le xp.le hx1 _) (by positivity)
    _ < 4*x := by
      rw [← mul_div_assoc, mul_one, div_lt_iff (pow_pos (by linarith : 0 < 1-x) 2)]
      have hs : 2 < 4*(1-x)^2 := by nlinarith [sq_nonneg (x-1/4)]
      nlinarith [mul_lt_mul_of_pos_right hs xp]
    _ ≤ 4*beta^N := mul_le_mul_of_nonneg_left
      (pow_le_pow_left zp.le (by norm_num [z,beta]) _) (by norm_num)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ} {i : ι}
theorem transverse_patch_mass (hN : 2 ≤ (n i).toNat) (w : (ι → ℤ) → ℚ)
    (hw : ∀ h ∈ screen n, 0 ≤ w h ∧ w h ≤ (1/2:ℚ)^(volume n - volume h)) :
    let s := ∑ h ∈ (screen n).filter (fun h => area h i < area n i), w h
    0 ≤ s ∧ s < 4*beta^(n i).toNat := by
  let N := (n i).toNat
  let t := area n i
  let S := (screen n).filter (fun h => area h i < t)
  let A := fun h => t - area h i - 1
  let J := fun h : ι → ℤ => N - (h i).toNat
  change 0 ≤ ∑ h ∈ S, w h ∧ ∑ h ∈ S, w h < 4*beta^N
  refine ⟨sum_nonneg (fun h hh => (hw h (mem_filter.mp hh).1).1),?_⟩
  have ha : ∀ h ∈ S, A h ∈ range (t-1) := by
    intro h hh
    obtain ⟨hh',ha⟩ := mem_filter.mp hh
    have := area_pos hh' i
    rw [mem_range]
    dsimp only [A]
    omega
  rw [← sum_fiberwise_of_maps_to ha]
  apply lt_of_le_of_lt _ (patchSum hN (t-1))
  apply sum_le_sum
  intro a ha'
  have hj : ∀ h ∈ S.filter (fun h => A h = a), J h ∈ range N := by
    intro h hh
    have h1 := (mem_filter.mp (mem_filter.mp hh).1).1
    have := toNat_pos (mem_screen.mp h1 i).1
    rw [mem_range]
    dsimp only [J]
    omega
  rw [← sum_fiberwise_of_maps_to hj]
  apply sum_le_sum
  intro j hj'
  let s := (S.filter (fun h => A h = a)).filter (fun h => J h = j)
  have he : ∀ h ∈ s, h ∈ screen n ∧ area h i + (a+1) = area n i ∧
        (h i).toNat+j = (n i).toNat := by
    intro h hh
    obtain ⟨hh,hj⟩ := mem_filter.mp hh
    obtain ⟨hh,ha⟩ := mem_filter.mp hh
    obtain ⟨hh,hm⟩ := mem_filter.mp hh
    have hl := Int.toNat_le_toNat (mem_screen.mp hh i).2
    dsimp only [J,A,N,t] at hj ha hm
    exact ⟨hh,by omega,by omega⟩
  have hm : ∀ h ∈ s, w h ≤ (1/2:ℚ)^(N*(a+1)+j) := by
    intro h hh
    obtain ⟨hh',ha,hj⟩ := he h hh
    apply (hw h hh').2.trans
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    rw [← area_volume n i,← area_volume h i]
    have h1 : area h i = t-(a+1) := by dsimp only [t]; omega
    have h2 : (h i).toNat = N-j := by dsimp only [N]; omega
    rw [h1,h2]
    exact delta_lower (by have := mem_range.mp ha'; omega) (mem_range.mp hj').le
  apply le_trans (sum_le_card_nsmul s _ _ hm)
  rw [nsmul_eq_mul]
  have hc : (s.card : ℚ) ≤ (a:ℚ)+1 := by exact_mod_cast fiber_card he
  calc
    _ ≤ ((a:ℚ)+1)*((1/2:ℚ)^(N*(a+1)+j)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring


theorem sharp_patch_card (hN : 2 ≤ (n i).toNat) :
    0 ≤ (Grid.Longitudinal.shortPatches n i).card / (2:ℚ)^volume n ∧
      (Grid.Longitudinal.shortPatches n i).card / (2:ℚ)^volume n <
        4*beta^(n i).toNat := by
  rw [Grid.Longitudinal.patch_card]
  exact transverse_patch_mass hN _ fun h hh => by
    rw [Grid.Longitudinal.patchWeight,
      Grid.Longitudinal.power_ratio 2 (by norm_num) (Grid.Longitudinal.volume_le hh)]
    exact ⟨by positivity, le_rfl⟩

end Grid.Estimates
