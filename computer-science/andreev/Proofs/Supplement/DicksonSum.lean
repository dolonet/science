import DicksonCount
import DicksonLists

namespace Andreev.Dickson

variable {E K : Type} [Field E] [Fintype E] [Field K] [Fintype K]

theorem over_sum (e : K →+* E) (tw : Bool) (χ : Eˣ →* Multiplicative (ZMod 3))
    (b : Bool) :
    ∑ z : K, (over e tw χ b z).card = (part (Fintype.card K) tw χ b).card := by
  classical
  let S := part (Fintype.card K) tw χ b
  have he : S.filter (fun u => J u ∈ Finset.univ.image e) = S := by
    refine Finset.filter_true_of_mem ?_
    intro u hu
    obtain ⟨z,hz⟩ := (mem_part.mp hu).1.descend e
    exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,hz⟩
  have count := Finset.sum_card_fiberwise_eq_card_filter S (Finset.univ.image e) J
  rw [he,Finset.sum_image (fun _ _ _ _ h => e.injective h)] at count
  exact count

theorem ends_card (h2 : (2 : K) ≠ 0) : (ends K).card = 2 := by
  classical
  refine Finset.card_pair ?_
  intro h
  have hz : (2 : K)*2 = 0 := by rw [two_mul]; linear_combination h
  exact (mul_ne_zero h2 h2) hz

theorem Mode.part_card {q : ℕ} {tw : Bool} (mode : Mode q (Fintype.card E) tw)
    (hq : 2 ≤ q) {χ : Eˣ →* Multiplicative (ZMod 3)} (ker : Kernel χ) :
    3 * (part q tw χ false).card = order q tw ∧
    (part q tw χ true).card = 2 * (part q tw χ false).card := by
  have h := mode.count_cube hq ker
  have sum := Finset.filter_card_add_filter_neg_card_eq_card (s := group E q tw) (fun u => χ u = 1)
  rw [mode.card_group hq] at sum
  change (part q tw χ false).card + (part q tw χ true).card = order q tw at sum
  change 3 * (part q tw χ false).card = order q tw at h
  exact ⟨h,by omega⟩

#print axioms over_sum
#print axioms ends_card
#print axioms Mode.part_card

end Andreev.Dickson
