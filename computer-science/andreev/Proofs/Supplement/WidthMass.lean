import CollisionMass
import RealBound

namespace Andreev.ListWidth

open Finset

/-- The diagonal contributes every row. Each off-diagonal ordered pair
contributes at most the agreement cap. -/
private theorem total_mass_le {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]
    (f : X → I → X) {k : ℕ}
    (agree : ∀ i j, i ≠ j → (univ.filter fun x => f x j = f x i).card ≤ k) :
    ∑ x : X, Word.mass (f x) ≤
      Fintype.card I * ((Fintype.card I - 1) * k + Fintype.card X) := by
  classical
  simp only [Word.mass, card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : I, ((Fintype.card I - 1) * k + Fintype.card X) := by
      refine sum_le_sum fun i _ => ?_
      rw [sum_comm]
      rw [← sum_erase_add univ _ (mem_univ i)]
      simp only [if_true, sum_const, smul_eq_mul, Nat.mul_one, card_univ]
      apply Nat.add_le_add_right
      calc
        _ ≤ ∑ _j ∈ (univ : Finset I).erase i, k := by
          refine sum_le_sum fun j hj => ?_
          rw [← card_filter]
          exact agree i j (mem_erase.mp hj).1.symm
        _ = _ := by simp [card_erase_of_mem (mem_univ i)]
    _ = _ := by simp

/-- An upper bound on the sum of reciprocal row widths. -/
theorem inverse_widths {I X : Type} [Fintype I] [Nonempty I] [Fintype X] [DecidableEq X]
    (s : X → Finset X) (f : X → I → X) (fit : ∀ x i, f x i ∈ s x) {k : ℕ}
    (agree : ∀ i j, i ≠ j → (univ.filter fun x => f x j = f x i).card ≤ k) :
    (∑ x : X, 1 / ((s x).card : ℝ)) ≤
      (k : ℝ) + ((Fintype.card X : ℝ) - k) / Fintype.card I := by
  classical
  let n : ℕ := Fintype.card I
  have hn : 0 < n := Fintype.card_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have row x : 1 / ((s x).card : ℝ) ≤ (Word.mass (f x) : ℝ) / (n : ℝ)^2 := by
    have hw : 0 < (s x).card := card_pos.mpr
      ⟨f x (Classical.choice ‹Nonempty I›), fit x _⟩
    have hwR : (0 : ℝ) < (s x).card := by exact_mod_cast hw
    have image_le : (univ.image (f x)).card ≤ (s x).card := by
      apply card_le_card
      intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact fit x i
    have lower : n^2 ≤ (s x).card * Word.mass (f x) :=
      (Word.square_le (f x)).trans (Nat.mul_le_mul_right _ image_le)
    have lowerR : (n : ℝ)^2 ≤ (s x).card * (Word.mass (f x) : ℝ) := by exact_mod_cast lower
    rw [le_div_iff (sq_pos_of_pos hnR), div_mul_eq_mul_div, one_mul, div_le_iff hwR]
    simpa [mul_comm] using lowerR
  calc
    _ ≤ ∑ x : X, (Word.mass (f x) : ℝ) / (n : ℝ)^2 := sum_le_sum fun x _ => row x
    _ = (↑(∑ x : X, Word.mass (f x)) : ℝ) / (n : ℝ)^2 := by
      rw [← sum_div, Nat.cast_sum]
    _ ≤ (↑(n * ((n - 1) * k + Fintype.card X)) : ℝ) / (n : ℝ)^2 :=
      div_le_div_of_nonneg_right (by exact_mod_cast total_mass_le f agree) (sq_nonneg _)
    _ = _ := by
      change _ = (k : ℝ) + ((Fintype.card X : ℝ) - k) / n
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (Nat.one_le_of_lt hn), Nat.cast_one]
      field_simp [hnR.ne']
      ring

end Andreev.ListWidth

#print axioms Andreev.ListWidth.inverse_widths
