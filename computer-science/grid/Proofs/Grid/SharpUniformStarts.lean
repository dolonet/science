import Grid.SharpUniformPatches
import Mathlib.Order.PiLex

/-! The search error is indexed by normalized sets of shifts. This gives
the loss argument access to individual shift sets. -/
namespace Grid.Longitudinal
open Finset Estimates
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}
variable {i : ι} {T : Finset (ι → ℤ)}

noncomputable def transverseStarts (n : ι → ℤ) (i : ι) : Finset (Finset (ι → ℤ)) := by
  classical
  exact (shapes (axes ι) (screen n)).filter (fun T => Spread T i)

theorem mem_transverseStarts :
    T ∈ transverseStarts n i ↔ T ∈ shapes (axes ι) (screen n) ∧ Spread T i := by
  classical
  exact mem_filter

theorem transverseStarts_subset (n : ι → ℤ) (i : ι) :
    transverseStarts n i ⊆ shapes (axes ι) (screen n) := fun _ h => (mem_transverseStarts.mp h).1

private theorem sideData (ht : T ∈ shapes (axes ι) (screen n)) :
    T ∈ masks (sides T) ∧ (fits (screen n) T).card = volume (n-sides T+1) := by
  have hh := shape_bounds ht
  have hm : T ∈ masks (sides T) := by
    rw [masks_eq_fiber hh]
    exact mem_filter.mpr ⟨ht,rfl⟩
  exact ⟨hm,fits_card hh hm⟩

theorem transverseStarts_loss (ht : T ∈ transverseStarts n i) :
    (n i).toNat ≤ (screen n).card - (fits (screen n) T).card := by
  obtain ⟨ht,hs⟩ := mem_transverseStarts.mp ht
  let h := n - sides T + 1
  have hh : h ∈ screen n := dual_mem (shape_bounds ht)
  obtain ⟨hm,hc⟩ := sideData ht
  have hm' : T ∈ masks (n-h+1) := by rwa [show n-h+1 = sides T from dual_twice n (sides T)]
  have ha := (spread_side (i:=i) hh hm').mpr hs
  have hv := Int.toNat_le_toNat (mem_screen.mp hh i).2
  rw [screen_card,hc,← area_volume n i,← area_volume h i]
  have h1 := Nat.mul_le_mul_right (area h i) hv
  have h2 := Nat.mul_le_mul_left ((n i).toNat) (show area h i+1 ≤ area n i by omega)
  rw [Nat.mul_add, Nat.mul_one] at h2
  omega

theorem spreadSearches_eq (n : ι → ℤ) (i : ι) :
    spreadSearches n i = (transverseStarts n i).biUnion (byStart (screen n)) := by
  ext f
  constructor
  · intro hm
    obtain ⟨h,hh,hf⟩ := mem_biUnion.mp hm
    obtain ⟨hh,hlt⟩ := mem_filter.mp hh
    obtain ⟨T,ht,hg⟩ := mem_biUnion.mp hf
    have hs := (spread_side hh ht).mp hlt
    rw [masks_eq_fiber (dual_mem hh),mem_filter] at ht
    exact mem_biUnion.mpr ⟨T,mem_transverseStarts.mpr ⟨ht.1,hs⟩,hg⟩
  · intro hm
    obtain ⟨T,ht,hf⟩ := mem_biUnion.mp hm
    obtain ⟨ht,hs⟩ := mem_transverseStarts.mp ht
    obtain ⟨A,B,hv,ef⟩ := (mem_start ht).mp hf
    exact spread_iff.mpr ⟨A,B,T,hv,ef,hs⟩

theorem transverseStarts_count (n : ι → ℤ) (i : ι) :
    ((spreadSearches n i).card : ℚ) / 3^volume n =
      ∑ T ∈ transverseStarts n i,
        (((3:ℕ)^(fits (screen n) T).card - 1 : ℕ) : ℚ) / 3^volume n := by
  rw [spreadSearches_eq,card_biUnion (fun _ ht _ hu =>
    start_disjoint (transverseStarts_subset n i ht) (transverseStarts_subset n i hu)),
    Nat.cast_sum,sum_div]
  exact sum_congr rfl fun T ht => by rw [card_byStart (transverseStarts_subset n i ht)]

/-- Strictness comes from removing the all-free labelling from each shift set. -/
theorem sharp_search_card_of_tail
    (tail : (∑ T ∈ transverseStarts n i, (1/3:ℚ)^
      ((screen n).card - (fits (screen n) T).card)) ≤ 4*beta^(n i).toNat) :
    0 ≤ (spreadSearches n i).card / (3:ℚ)^volume n ∧
      (spreadSearches n i).card / (3:ℚ)^volume n < 4*beta^(n i).toNat := by
  refine ⟨by positivity, ?_⟩
  rw [transverseStarts_count]
  rcases (transverseStarts n i).eq_empty_or_nonempty with hempty | hnonempty
  · rw [hempty,sum_empty]
    exact mul_pos (by norm_num) (pow_pos betaPos _)
  apply lt_of_lt_of_le (sum_lt_sum_of_nonempty hnonempty ?_) tail
  intro T ht
  have ht' := transverseStarts_subset n i ht
  have hc := (sideData ht').2
  have hl := volume_le (dual_mem (shape_bounds ht'))
  rw [screen_card]
  rw [← power_ratio 3 (by norm_num) (show (fits (screen n) T).card ≤ volume n by
    rwa [hc])]
  have hpow : 1 ≤ (3:ℕ)^(fits (screen n) T).card := Nat.one_le_pow _ 3 (by decide)
  rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  exact div_lt_div_of_pos_right (sub_lt_self _ (by norm_num)) (by positivity)

end Grid.Longitudinal
