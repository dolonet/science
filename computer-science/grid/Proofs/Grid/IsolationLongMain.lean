import Grid.IsolationLongWeights

/-!
# Theorem 12. Patches and searches

The exact transverse remainders are sums of the nonnegative weights of
shortened cross-sections. All bounds hold for any selected axis of length
at least two, without any comparison with the other lengths.
-/

namespace Grid.Longitudinal
open Finset Estimates
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ι → ℤ}

def remainder (n : ι → ℤ) (i : ι) (w : (ι → ℤ) → ℚ) : ℚ :=
  ∑ h ∈ (screen n).filter (fun h => area h i < area n i), w h

theorem split (n : ι → ℤ) (i : ι) (w : (ι → ℤ) → ℚ) :
    ∑ h ∈ screen n, w h =
      ∑ h ∈ (screen n).filter (fun h => area h i = area n i), w h + remainder n i w := by
  have he : (screen n).filter (fun h => area h i < area n i) =
      (screen n).filter (fun h => ¬ area h i = area n i) := by
    ext h
    rw [mem_filter,mem_filter,and_congr_right_iff]
    intro hh
    have := cross_le hh i
    omega
  rw [remainder,he,sum_filter_add_sum_filter_not]

theorem patch_exact (hn : ∀ k, 1 ≤ n k) (i : ι) :
    ((Grid.patches n).card : ℚ) / 2^volume n =
      (1 - lam (area n i)^(n i).toNat) / (1 - lam (area n i)) +
        remainder n i (patchWeight n) := by
  have ht := area_pos (mem_screen.mpr fun k => ⟨hn k,le_rfl⟩) i
  have hl := (lamBounds ht).2
  rw [patch_total,split n i,patch_main hn,
    Estimates.patches (show lam (area n i) < 1 by linarith)]

theorem search_exact (hn : ∀ k, 1 ≤ n k) (i : ι) :
    ((searches (screen n)).card : ℚ) / 3^volume n =
      ((1-mu (area n i)) * (1-(2*mu (area n i))^(n i).toNat)) /
        (1-2*mu (area n i)) + remainder n i (searchWeight n) := by
  have ht := area_pos (mem_screen.mpr fun k => ⟨hn k,le_rfl⟩) i
  have hl := (muBounds ht).2
  rw [search_total,split n i,search_main hn]
  have hN := toNat_pos (hn i)
  have he : (n i).toNat = ((n i).toNat - 1)+1 := (Nat.sub_add_cancel hN).symm
  rw [he,longitudinal (show 2*mu (area n i) < 1 by linarith)]

theorem theorem12_patches_searches (hn : ∀ k, 1 ≤ n k) (i : ι) (hN : 2 ≤ (n i).toNat) :
    ∃ Ei Er : ℚ,
      ((Grid.patches n).card : ℚ) / 2^volume n =
        (1-lam (area n i)^(n i).toNat)/(1-lam (area n i)) + Ei ∧
      ((searches (screen n)).card : ℚ) / 3^volume n =
        ((1-mu (area n i))*(1-(2*mu (area n i))^(n i).toNat))/(1-2*mu (area n i)) + Er ∧
      0 ≤ Ei ∧ Ei < 20*beta^(n i).toNat ∧
      0 ≤ Er ∧ Er < 20*beta^(n i).toNat ∧
      (area n i = 1 → Ei = 0 ∧ Er = 0) := by
  have hi := transverse_rectangles hN _ (patch_majorant n)
  have hr := transverse_rectangles hN _ (search_majorant n)
  exact ⟨_,_,patch_exact hn i,search_exact hn i,hi.1,hi.2,hr.1,hr.2,
    fun ht => ⟨transverse_row n i ht _,transverse_row n i ht _⟩⟩

end Grid.Longitudinal

