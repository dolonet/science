import ProgramCostLists

/-! Strict bounds on the number of switches below a given width. -/

open scoped BigOperators
open DG285.ProgramCost (Family Input Table)

namespace Andreev.Cost

variable {K Index : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype Index]
variable {S : Finset K} {s k : ℕ}

def dataVolume (T : Table S s) (x : Input s) : ℕ :=
  ∏ i, (T.dataList i (x i)).card

private theorem card_filter_narrow_le (width : S → ℕ) (R M cutoff : ℕ)
    (bound : ∀ selected : Fin (cutoff + 1) ↪ S,
      M ≤ R * ∏ i, width (selected i)) :
    (Finset.univ.filter (fun z => R * width z ^ (cutoff + 1) < M)).card ≤ cutoff := by
  let narrow := Finset.univ.filter (fun z => R * width z ^ (cutoff + 1) < M)
  change narrow.card ≤ cutoff
  by_contra tooMany
  have enough : cutoff + 1 ≤ narrow.card := by omega
  have selectCard : Fintype.card (Fin (cutoff + 1)) ≤ Fintype.card ↥narrow := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using enough
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le selectCard
  let selected : Fin (cutoff + 1) ↪ S := pick.trans ⟨Subtype.val, Subtype.val_injective⟩
  have nonempty : narrow.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z, hz, largest⟩ := Finset.exists_max_image narrow width nonempty
  have narrowWidth : R * width z ^ (cutoff + 1) < M := (Finset.mem_filter.mp hz).2
  have productBound : (∏ i, width (selected i)) ≤ width z ^ (cutoff + 1) := by
    calc
      _ ≤ ∏ _i : Fin (cutoff + 1), width z :=
        Finset.prod_le_prod' (fun i _ => largest (selected i) (pick i).property)
      _ = _ := by simp
  exact (not_le_of_gt narrowWidth) ((bound selected).trans (Nat.mul_le_mul_left R productBound))

variable {T : Table S s} (family : Family T k Index)

theorem Family.card_narrow_switches_le :
    (Finset.univ.filter (fun z : S => (T.switchAvailable z).card ^ (k + 1) <
      Fintype.card Index)).card ≤ k := by
  simpa only [one_mul] using
    card_filter_narrow_le (fun z : S => (T.switchAvailable z).card) 1
      (Fintype.card Index) k (fun selected => by
        simpa only [one_mul] using family.card_le_switch_product selected)

theorem Family.card_narrow_switches_with_data_le (hs : s ≤ k) :
    (Finset.univ.filter (fun z : S => dataVolume T family.commonInput *
      (T.switchAvailable z).card ^ (k + 1 - s) < Fintype.card Index)).card ≤ k - s := by
  rw [show k + 1 - s = (k - s) + 1 by omega]
  apply card_filter_narrow_le
  intro selected
  exact family.card_le_mixed_product selected (by simp only [Fintype.card_fin]; omega)

theorem Family.card_le_dataVolume_mul_field_pow (hk : k < Fintype.card K) :
    Fintype.card Index ≤ dataVolume T family.commonInput * Fintype.card K ^ (k + 1 - s) := by
  by_cases hs : s ≤ k + 1
  · exact family.card_le_data_mul_field_pow hk hs
  · simpa only [show k + 1 - s = 0 by omega, pow_zero, mul_one] using
      family.card_le_data_product (by omega)

theorem Family.input_count_le_of_dataVolume_lt_card
    (hlt : dataVolume T family.commonInput < Fintype.card Index) : s ≤ k := by
  by_contra h
  exact (not_le_of_gt hlt) (family.card_le_data_product (by omega))

#print axioms Family.card_narrow_switches_le
#print axioms Family.card_narrow_switches_with_data_le
#print axioms Family.card_le_dataVolume_mul_field_pow
#print axioms Family.input_count_le_of_dataVolume_lt_card

end Andreev.Cost
