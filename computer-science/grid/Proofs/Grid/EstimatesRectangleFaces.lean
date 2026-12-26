import Grid.EstimatesRectangles
import Grid.EstimatesUniform

/-! # Appendix C.1. The dimension-free bound on transverse face losses -/

namespace Grid.Estimates
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ι → ℤ}

def activeAxes (n : ι → ℤ) (i : ι) := (univ.erase i).filter (fun j => 1 < n j)

theorem active_prod (hn : ∀ j, 1 ≤ n j) (i : ι) :
    (∏ j ∈ activeAxes n i, (n j).toNat) = area n i := by
  apply prod_subset (filter_subset _ _)
  intro j hj h
  have he : ¬ 1 < n j := fun he => h (mem_filter.mpr ⟨hj,he⟩)
  rw [le_antisymm (not_lt.mp he) (hn j)]
  rfl

theorem transverse_area (hn : ∀ j, 1 ≤ n j) (i : ι) {j : ι}
    (hj : j ∈ activeAxes n i) :
    (n i).toNat * 2^((activeAxes n i).card-1) ≤ area n j := by
  have hij := (mem_erase.mp (mem_filter.mp hj).1).1.symm
  have hi : i ∈ (univ : Finset ι).erase j := mem_erase.mpr ⟨hij,mem_univ i⟩
  have hs : (activeAxes n i).erase j ⊆ ((univ : Finset ι).erase i).erase j :=
    erase_subset_erase j (filter_subset _ _)
  have he : (∏ k ∈ (activeAxes n i).erase j, (n k).toNat)
              = ∏ k ∈ ((univ : Finset ι).erase i).erase j, (n k).toNat := by
    apply prod_subset hs
    intro k hk h
    obtain ⟨hne,hk'⟩ := mem_erase.mp hk
    have hu : ¬ 1 < n k := fun he => h
      (mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hk',he⟩⟩)
    rw [le_antisymm (not_lt.mp hu) (hn k)]
    rfl
  unfold area
  rw [← mul_prod_erase _ (fun j => (n j).toNat) hi,erase_right_comm,← he,
      ← card_erase_of_mem hj, ← prod_const (s := (activeAxes n i).erase j)]
  apply Nat.mul_le_mul_left
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro k hk
  exact Int.lt_toNat.mpr (mem_filter.mp (mem_erase.mp hk).2).2

theorem transverse_faces (hn : ∀ j, 1 ≤ n j) (i : ι) {z : ℚ}
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (∑ j ∈ activeAxes n i, z^area n j) ≤ faceBudget (n i).toNat (activeAxes n i).card z := by
  have hb := sum_le_card_nsmul (activeAxes n i) (fun j => z^area n j)
    (z^((n i).toNat * 2^((activeAxes n i).card-1)))
    (fun _ hj => pow_le_pow_of_le_one hz hz' (transverse_area hn i hj))
  simpa only [nsmul_eq_mul,faceBudget] using hb

end Grid.Estimates
