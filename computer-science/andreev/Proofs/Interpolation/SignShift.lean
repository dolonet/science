import PowerTest

open Finset
open scoped BigOperators

namespace Andreev.Signs

theorem sign_shift {K : Type} [Field K] (C : K → ℝ) (S E : Finset K)
    {q b : ℝ} (hq : 0 ≤ q) (hb : 0 ≤ b) (all : ∀ a, C a ≤ q)
    (good : ∀ a, a ∉ E → C a ≤ b) :
    (∑ y ∈ S, ∑ z ∈ S, C (y - z)) ≤ E.card * (S.card : ℝ) * q + b * (S.card : ℝ)^2 := by
  classical
  have row (y : K) : (∑ z ∈ S, C (y - z)) ≤ E.card * q + S.card * b := by
    let shift : K ↪ K := ⟨fun z => y - z, sub_right_injective⟩
    have exceptional : (S.filter fun z => y - z ∈ E).card ≤ E.card := by
      rw [← card_map shift]
      apply card_le_card
      intro a ha
      obtain ⟨z, hz, rfl⟩ := mem_map.mp ha
      exact (mem_filter.mp hz).2
    rw [← sum_filter_add_sum_filter_not S (fun z => y - z ∈ E) (fun z => C (y - z))]
    apply add_le_add
    · calc
        (∑ z ∈ S.filter (fun z => y - z ∈ E), C (y - z))
            ≤ ∑ _z ∈ S.filter (fun z => y - z ∈ E), q := sum_le_sum fun z _ => all (y - z)
        _ ≤ E.card * q := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr exceptional) hq
    · calc
        (∑ z ∈ S.filter (fun z => y - z ∉ E), C (y - z))
            ≤ ∑ _z ∈ S.filter (fun z => y - z ∉ E), b :=
          sum_le_sum fun z hz => good (y - z) (mem_filter.mp hz).2
        _ ≤ S.card * b := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hb
  calc
    (∑ y ∈ S, ∑ z ∈ S, C (y - z)) ≤ ∑ _y ∈ S, (E.card * q + S.card * b) :=
      sum_le_sum fun y _ => row y
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      ring

end Andreev.Signs

#print axioms Andreev.Signs.sign_shift
