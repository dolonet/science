import TraceLists
import PaddedTests

/-! Materialize the comparison tests at degree k, including the free rows. -/
namespace Andreev.Comparison

open Andreev.Digits Andreev.CubicFiber

variable {K E T I J : Type*} [Field K] [Field E] [Fintype K] [Fintype T]
  [Fintype I] [Fintype J]

/-- Leave exactly k − D rows outside U. Every comparison address is retained. -/
theorem retained_rows (x : T → K) (k D : ℕ) (hk : k ≤ Fintype.card K / 3)
    (hD : 0 < D) (hd : D ≤ k) (hn : 6 * (Fintype.card T - 1) ≤ D) :
    ∃ U : Finset K, (∀ t, x t ∈ U) ∧ k - D = Fintype.card K - U.card ∧
      2 * Fintype.card K ≤ 3 * U.card := by
  classical
  let A := Finset.univ.image x
  have ha : A.card ≤ Fintype.card T := Finset.card_image_le
  have hz : k - D ≤ Aᶜ.card := by rw [Finset.card_compl]; omega
  obtain ⟨Z, hsub, hc⟩ := Finset.le_card_iff_exists_subset_card.mp hz
  refine ⟨Zᶜ, fun t => Finset.mem_compl.mpr ?_, ?_, ?_⟩
  · intro hm
    exact Finset.mem_compl.mp (hsub hm) (Finset.mem_image_of_mem x (Finset.mem_univ _))
  · rw [Finset.card_compl]
    omega
  · rw [Finset.card_compl]
    omega

theorem split_comparison_table {x : T → K} (e : T)
    (left : SideData (I := I) x) (right : SideData (I := J) x)
    (hq : Fintype.card K % 3 = 1) (h₂ : (2 : K) ≠ 0)
    (b : ZMod 3) (hb : b ≠ 0) (k D : ℕ) (hk : k ≤ Fintype.card K / 3)
    (hD : 0 < D) (hd : D ≤ k)
    (hn : 6 * (Fintype.card T - 1) ≤ D)
    (hsmall : (200 : ℝ) * (D : ℝ) ≤ Real.sqrt (Fintype.card K)) :
    Tested x k (LinearMap.range (pull left.i) ⊔ LinearMap.range (pull right.i)) e b := by
  obtain ⟨U, hu, hr, hs⟩ := retained_rows x k D hk hD hd hn
  exact tested_of_readable x U e b _ k D hu hd hr.le (readable_of_trace (RingHom.id K)
    x U e b _ D hu (split_orbit_readout e left right hq h₂ b hb U D hD hn hsmall hs))

theorem nonsplit_comparison_table [Fintype E] {x : T → K} (ι : K →+* E) (e : T)
    (left : SideData (I := I) (ι ∘ x)) (right : SideData (I := J) (ι ∘ x))
    (hE : Fintype.card E = Fintype.card K ^ 2)
    (hq : Fintype.card K % 3 = 2) (h₂ : (2 : K) ≠ 0)
    (b : ZMod 3) (hb : b ≠ 0) (k D : ℕ) (hk : k ≤ Fintype.card K / 3)
    (hD : 0 < D) (hd : D ≤ k)
    (hn : 6 * (Fintype.card T - 1) ≤ D)
    (hsmall : (200 : ℝ) * (D : ℝ) ≤ Real.sqrt (Fintype.card K)) :
    Tested x k (LinearMap.range (pull left.i) ⊔ LinearMap.range (pull right.i)) e b := by
  obtain ⟨U, hu, hr, hs⟩ := retained_rows x k D hk hD hd hn
  exact tested_of_readable x U e b _ k D hu hd hr.le (readable_of_trace ι
    x U e b _ D hu (nonsplit_orbit_readout ι e left right hE hq h₂ b hb U D hD hn hsmall hs))

#print axioms retained_rows
#print axioms split_comparison_table
#print axioms nonsplit_comparison_table

end Andreev.Comparison
