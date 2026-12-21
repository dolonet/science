import RetainTime

namespace Andreev.Network

/-- Retain all required and sampled rows while reserving exactly `k - D` forced zeros. -/
theorem keep_sample {K T : Type} [Fintype K] [Fintype T] [DecidableEq K] {D k : ℕ}
    (y : T → K) (S : Finset K) (hd : D ≤ k)
    (room : S.card + Fintype.card T + k ≤ Fintype.card K + D) :
    ∃ U : Finset K, S ⊆ U ∧ (∀ t, y t ∈ U) ∧ k = Uᶜ.card + D := by
  let R := S ∪ Finset.univ.image y
  have imageBound : (Finset.univ.image y).card ≤ Fintype.card T :=
    Finset.card_image_le
  have retainedBound : R.card ≤ S.card + Fintype.card T :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left imageBound _)
  have zeroRoom : k - D ≤ Rᶜ.card := by
    rw [Finset.card_compl]
    omega
  obtain ⟨Z, sub, card⟩ := Finset.le_card_iff_exists_subset_card.mp zeroRoom
  have retain : R ⊆ Zᶜ := fun _ h =>
    Finset.mem_compl.mpr fun hz => Finset.mem_compl.mp (sub hz) h
  refine ⟨Zᶜ, (Finset.subset_union_left _ _).trans retain, fun t => retain ?_, ?_⟩
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem y (Finset.mem_univ t)))
  · rw [compl_compl, card, Nat.sub_add_cancel hd]

#print axioms Andreev.Network.keep_sample

end Andreev.Network
