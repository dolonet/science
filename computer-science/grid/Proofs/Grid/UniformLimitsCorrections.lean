import Grid.Corrections
import Grid.EstimatesGrowingFaces

/-! The first corrections use only the axes of length greater than one. -/
namespace Grid.Estimates
open Finset
variable {d : ℕ} {n : Fin d → ℤ}

def activeFaceSum (n : Fin d → ℤ) (z : ℚ) : ℚ :=
  ∑ j ∈ nonunit n, z^area n j

theorem omitted_face_bound (hn : ∀ j, 1 ≤ n j) {z : ℚ}
    (hz : 0 ≤ z) (hz₁ : z ≤ 1) {e : ℕ} (he : e ≤ volume n) :
    0 ≤ faceSum (area n) z - activeFaceSum n z ∧
      faceSum (area n) z - activeFaceSum n z ≤ d * z^e := by
  let s := univ.filter (fun j => ¬1 < n j)
  have heq : faceSum (area n) z - activeFaceSum n z = ∑ j ∈ s, z^area n j := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (sum_filter_add_sum_filter_not univ (fun j => 1 < n j)
      (fun j => z^area n j)).symm
  rw [heq]
  refine ⟨sum_nonneg (fun _ _ => pow_nonneg hz _), ?_⟩
  apply le_trans (sum_le_card_nsmul s _ (z^e) _)
  · have hc : s.card ≤ d := by simpa using card_le_univ s
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg hz _)
  intro j hj
  rw [unit_area (le_antisymm (not_lt.mp (mem_filter.mp hj).2) (hn j))]
  exact pow_le_pow_of_le_one hz hz₁ he

/-- Uniform fixed-dimensional first corrections, with the exponent
rounded up and all unit axes removed from the leading sums. -/
theorem corollary13_actual (hn : ∀ j, 1 ≤ n j) (l : Fin d) (hl : ∀ j, n j ≤ n l)
    (hN : 2 ≤ (n l).toNat) (ht : d ≤ area n l) :
    let c := counts n
    let e := exponent (n l).toNat (area n l)
    (∀ y : ℚ, c.a ≤ y → y ≤ c.r →
      |1-c.g/y-2*activeFaceSum n beta| ≤ (errG d + 2*d) * rho e) ∧
    |(c.r-c.a)/c.r - 2*activeFaceSum n (1/3)| ≤ (errP d + 2*d) * mu e := by
  let e := exponent (n l).toNat (area n l)
  have he : e ≤ volume n := (exponent_range hN).2.trans (by
    rw [← area_volume n l]
    exact Nat.mul_le_mul_right _ hN)
  obtain ⟨hgood,hpart⟩ := Grid.corollary13 hn l hl hN ht
  change (∀ y : ℚ, (counts n).a ≤ y → y ≤ (counts n).r →
    |1-(counts n).g/y-2*activeFaceSum n beta| ≤ (errG d + 2*d) * rho e) ∧
    |((counts n).r-(counts n).a)/(counts n).r - 2*activeFaceSum n (1/3)| ≤
      (errP d + 2*d) * mu e
  have add_omission {a z K : ℚ} (hz : 0 ≤ z) (hz₁ : z ≤ 1)
      (h : |a - 2*faceSum (area n) z| ≤ K * z^e) :
      |a - 2*activeFaceSum n z| ≤ (K+2*d)*z^e := by
    obtain ⟨h₁,h₂⟩ := omitted_face_bound hn hz hz₁ he
    rw [abs_le] at h ⊢
    exact ⟨by linarith only [h.1,h₁,h₂], by linarith only [h.2,h₁,h₂]⟩
  refine ⟨fun y h₁ h₂ => ?_, ?_⟩
  · exact add_omission betaPos.le betaLt.le (hgood y h₁ h₂)
  · exact add_omission (by norm_num) (by norm_num) hpart

end Grid.Estimates
