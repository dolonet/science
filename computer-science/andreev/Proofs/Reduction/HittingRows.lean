import CostFamily

namespace Andreev.Network

/-- Count samples confined to any one allowed set, then take their union. -/
theorem exists_hitting {I K : Type} [Fintype I] [Fintype K] [Nonempty K] {a : ℕ}
    (allowed : I → Finset K)
    (small : ∀ i, 3 * (allowed i).card ≤ 2 * Fintype.card K)
    (few : Fintype.card I * 2 ^ a < 3 ^ a) :
    ∃ sample : Fin a → K, ∀ i, ∃ j, sample j ∉ allowed i := by
  classical
  let bad (i : I) : Finset (Fin a → K) :=
    Finset.univ.image (fun (sample : Fin a → ↥(allowed i)) j => (sample j).val)
  have bad_card (i : I) : (bad i).card ≤ (allowed i).card ^ a := by
    simpa [bad, Fintype.card_fun, Fintype.card_coe] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin a → ↥(allowed i))))
        (f := fun sample j => (sample j).val))
  have scaled (i : I) : 3 ^ a * (bad i).card ≤ 2 ^ a * Fintype.card K ^ a := by
    calc
      3 ^ a * (bad i).card ≤ 3 ^ a * (allowed i).card ^ a :=
        Nat.mul_le_mul_left _ (bad_card i)
      _ ≤ 2 ^ a * Fintype.card K ^ a := by
        simpa only [mul_pow] using Nat.pow_le_pow_left (small i) a
  let badUnion := Finset.univ.biUnion bad
  have count : 3 ^ a * badUnion.card < 3 ^ a * Fintype.card K ^ a := by
    calc
      3 ^ a * badUnion.card ≤ ∑ i : I, 3 ^ a * (bad i).card := by
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ ≤ ∑ _i : I, 2 ^ a * Fintype.card K ^ a :=
        Finset.sum_le_sum (fun i _ => scaled i)
      _ = (Fintype.card I * 2 ^ a) * Fintype.card K ^ a := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, mul_assoc]
      _ < 3 ^ a * Fintype.card K ^ a :=
        Nat.mul_lt_mul_of_pos_right few (pow_pos Fintype.card_pos _)
  have card_lt : badUnion.card < (Finset.univ : Finset (Fin a → K)).card := by
    simpa [Fintype.card_fun] using Nat.lt_of_mul_lt_mul_left count
  by_contra noHit
  push_neg at noHit
  have covers : (Finset.univ : Finset (Fin a → K)) ⊆ badUnion := by
    intro sample _
    obtain ⟨i, confined⟩ := noHit sample
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨fun j => ⟨sample j, confined j⟩, Finset.mem_univ _, rfl⟩⟩
  exact (not_le_of_gt card_lt) (Finset.card_le_card covers)

end Andreev.Network

#print axioms Andreev.Network.exists_hitting
