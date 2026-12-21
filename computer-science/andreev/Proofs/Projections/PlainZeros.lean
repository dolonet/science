import PlainReading

namespace Andreev.Direct

theorem plain_zeros {K : Type} [Field K] [Fintype K] [DecidableEq K] {l k : ℕ}
    (T : Finset K) (card : T.card = 2 * l) (low : l ≤ k + 1)
    (high : k + l + 1 ≤ Fintype.card K) :
    ∃ Z : Finset K, Disjoint T Z ∧ Z.card + l = k + 1 := by
  have room : k + 1 - l ≤ Tᶜ.card := by
    rw [Finset.card_compl, card]
    omega
  obtain ⟨Z, subset, size⟩ := Finset.le_card_iff_exists_subset_card.mp room
  refine ⟨Z, disjoint_compl_right.mono_right subset, ?_⟩
  omega

#print axioms Andreev.Direct.plain_zeros

end Andreev.Direct
