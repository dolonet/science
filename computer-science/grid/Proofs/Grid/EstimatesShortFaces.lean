import Grid.EstimatesSampleCounts
import Grid.EstimatesPartial

/-! # Corollary 14. Bounds on the common numerator from actual searches -/

namespace Grid.Estimates
open Finset
variable {d : ℕ} {n : Fin d → ℤ}

theorem short_lower (hn : ∀ i, 1 ≤ n i) (l : Fin d) (hl : ∀ i, n i ≤ n l)
    (i : Fin d) (hi : 1 < n i) :
    (1-2*d*rho (area n l/2)) * (1/3:ℚ)^area n i ≤
      (spanningBlack (shorten n i) : ℚ)/3^volume n := by
  have hn' : ∀ j, 1 ≤ shorten n i j :=
    fun j => (mem_screen.mp ((shorten_mem hn i).mpr hi) j).1
  have hu := (spanning_loss (n:=shorten n i) hn' l).2
  have hf : (∑ j, beta^area (shorten n i) j) ≤ d * rho (area n l/2) := by
    have hh := sum_le_card_nsmul univ (fun j => beta^area (shorten n i) j)
      (rho (area n l/2)) (by
        intro j _
        apply pow_le_pow_of_le_one betaPos.le betaLt.le
        have h1 := area_le (n:=n) hn (hl j)
        have h2 := half_area hi j
        omega)
    simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using hh
  rw [scale_by_loss (shorten_volume (n:=n) hn i)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [hu,hf]

def unitSum (n : Fin d → ℤ) := ∑ i ∈ univ.filter (fun i => ¬1 < n i), (1/3:ℚ)^area n i

theorem omitted_units (hn : ∀ i, 1 ≤ n i) (l : Fin d) :
    0 ≤ unitSum n ∧ unitSum n ≤ d * mu ((n l).toNat * area n l) := by
  let s := univ.filter (fun i => ¬1 < n i)
  have he : unitSum n = (s.card:ℚ)*mu (volume n) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    have h := (mem_filter.mp hi).2
    rw [unit_area (le_antisymm (not_lt.mp h) (hn i))]
    rfl
  rw [he,area_volume]
  have hs : s.card ≤ d := by simpa using card_le_univ s
  constructor
  · unfold mu; positivity
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by unfold mu; positivity)

theorem sample_lower (hn : ∀ i, 1 ≤ n i) (l : Fin d) (hl : ∀ i, n i ≤ n l) :
    (1-2*d*rho (area n l/2)) * (faceSum (area n) (1/3)-unitSum n) ≤
    (good (screen n)).card / (3:ℚ)^volume n - (spanningBlack n:ℚ) / 3^volume n := by
  let s := univ.filter (fun i => 1 < n i)
  have hm : s.image (shorten n) ⊆ (screen n).erase n := by
    intro h hh
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    refine mem_erase.mpr ⟨?_,(shorten_mem hn i).mpr (mem_filter.mp hi).2⟩
    intro he
    have := congrFun he i
    rw [shorten_same] at this
    omega
  have hf : faceSum (area n) (1/3) - unitSum n = ∑ i ∈ s, (1/3:ℚ)^area n i := by
    rw [sub_eq_iff_eq_add]
    exact (sum_filter_add_sum_filter_not univ (fun i => 1 < n i)
      (fun i => (1/3:ℚ)^area n i)).symm
  have hn' : n ∈ screen n := mem_screen.mpr fun i => ⟨hn i,le_rfl⟩
  rw [hf,mul_sum,theorem10_good,← add_sum_erase _ _ hn',Nat.cast_add,add_div,add_sub_cancel_left,
      Nat.cast_sum,sum_div]
  apply le_trans (sum_le_sum (fun i hi => short_lower hn l hl i (mem_filter.mp hi).2))
  rw [← sum_image (f:=fun h => (spanningBlack h:ℚ)/3^volume n)
    (g:=shorten n) (fun _ _ _ _ e => shorten_injective n e)]
  exact sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => by positivity)

theorem sample_upper_normalized (hn : ∀ i, 1 ≤ n i) (l : Fin d) :
    (good (screen n)).card / (3:ℚ)^volume n - (spanningBlack n:ℚ) / 3^volume n ≤
      (searches (screen n)).card / (3:ℚ)^volume n - 1 + mu ((n l).toNat * area n l) := by
  have hs : (screen n).Nonempty := ⟨n,mem_screen.mpr fun i => ⟨hn i,le_rfl⟩⟩
  have hu := sample_upper (axes (Fin d)) hs
  rw [screen_card] at hu
  have hh : (good (screen n)).card + 3^volume n ≤
      (searches (screen n)).card + 1 + spanningBlack n := by
    have := sample_numerator (n:=n) hn
    omega
  have hz : ((good (screen n)).card:ℚ) + 3^volume n ≤
      (searches (screen n)).card + 1 + (spanningBlack n:ℚ) := by exact_mod_cast hh
  rw [area_volume,mu,div_pow,one_pow]
  field_simp
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [hz]

def shortFaces (hn : ∀ i, 1 ≤ n i) (l : Fin d) (hl : ∀ i, n i ≤ n l) {c : Counts}
    (hg : c.g = (good (screen n)).card / (3:ℚ)^volume n)
    (hr : c.r = (searches (screen n)).card / (3:ℚ)^volume n) :
    ShortFaces (n l).toNat (area n l) (area n) c ((spanningBlack n:ℚ)/3^volume n) where
  omitted := unitSum n
  unitAxes := omitted_units hn l
  shortened := by rw [hg]; exact sample_lower hn l hl
  include := by rw [hg,hr]; exact sample_upper_normalized hn l

end Grid.Estimates
