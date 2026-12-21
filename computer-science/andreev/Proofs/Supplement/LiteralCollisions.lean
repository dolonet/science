import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

open scoped BigOperators

namespace DG29

variable {I A : Type*} [Fintype I] [Fintype A] {H k : ℕ}

private def equalLabel (v : I → A → Fin H) (i : I) (a b : A) : ℕ :=
  if v i a = v i b then 1 else 0

/-- Count ordered pairs with equal labels on one row, by squaring the label frequencies. -/
private theorem row_collision_lower (v : I → A → Fin H) (i : I) :
    (Fintype.card A) ^ 2 ≤ H * ∑ a : A, ∑ b : A, equalLabel v i a b := by
  let indicator : A → Fin H → ℕ := fun a j => if v i a = j then 1 else 0
  let fiber : Fin H → ℕ := fun j => ∑ a : A, indicator a j
  have hfiber : (∑ j, fiber j) = Fintype.card A := by
    change (∑ j : Fin H, ∑ a : A, indicator a j) = _
    rw [Finset.sum_comm]
    simp [indicator, Finset.sum_ite_eq]
  have hcount :
      (∑ j, fiber j ^ 2) = ∑ a : A, ∑ b : A, equalLabel v i a b := by
    calc
      (∑ j, fiber j ^ 2) =
          ∑ j : Fin H, ∑ a : A, ∑ b : A, indicator a j * indicator b j := by
        simp only [fiber, pow_two, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_comm
      _ = ∑ a : A, ∑ b : A, ∑ j : Fin H, indicator a j * indicator b j := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = ∑ a : A, ∑ b : A, equalLabel v i a b := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        simp only [indicator, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        simp [equalLabel, eq_comm]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) (Finset.univ : Finset (Fin H))
    (fun _ => 1) fiber
  simp only [one_mul, one_pow, Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ,
    Fintype.card_fin, mul_one, hfiber, hcount] at hc
  exact hc

private theorem sum_equalLabel (v : I → A → Fin H) (a b : A) :
    (∑ i : I, equalLabel v i a b) = (Finset.univ.filter (fun i => v i a = v i b)).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rfl

/-- Row collisions counted over pairs of columns. Diagonal pairs occur on every row,
and each off-diagonal pair occurs at most `k` times. -/
private theorem collision_upper (v : I → A → Fin H)
    (h : ∀ a b : A, a ≠ b → (Finset.univ.filter (fun i : I => v i a = v i b)).card ≤ k) :
    (∑ i : I, ∑ a : A, ∑ b : A, equalLabel v i a b) ≤
      Fintype.card A * (Fintype.card I + (Fintype.card A - 1) * k) := by
  classical
  calc
    (∑ i : I, ∑ a : A, ∑ b : A, equalLabel v i a b) =
        ∑ a : A, ∑ b : A, ∑ i : I, equalLabel v i a b := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ ≤ ∑ _a : A, (Fintype.card I + (Fintype.card A - 1) * k) := by
      apply Finset.sum_le_sum
      intro a _
      let g := fun b : A => ∑ i : I, equalLabel v i a b
      change ∑ b : A, g b ≤ _
      rw [← Finset.sum_erase_add (Finset.univ : Finset A) g (Finset.mem_univ a)]
      have hdiag : g a = Fintype.card I := by
        simp [g, equalLabel]
      rw [hdiag, add_comm]
      apply Nat.add_le_add_left
      calc
        (∑ b ∈ (Finset.univ : Finset A).erase a, g b) ≤ ∑ _b ∈ (Finset.univ : Finset A).erase a, k := by
          apply Finset.sum_le_sum
          intro b hb
          change (∑ i : I, equalLabel v i a b) ≤ k
          rw [sum_equalLabel]
          exact h a b (Finset.mem_erase.mp hb).1.symm
        _ = _ := by simp [Finset.card_erase_of_mem]
    _ = _ := by simp

/-- If every pair of distinct columns agrees on at most `k` rows, the row count
times the column count is at most `H` times the row count plus the off-diagonal allowance. -/
theorem literalCollisionBound [Nonempty A] (v : I → A → Fin H)
    (h : ∀ a b : A, a ≠ b → (Finset.univ.filter (fun i : I => v i a = v i b)).card ≤ k) :
    Fintype.card I * Fintype.card A ≤ H * (Fintype.card I + (Fintype.card A - 1) * k) := by
  have htotal :
      Fintype.card I * (Fintype.card A) ^ 2 ≤ H *
        (Fintype.card A * (Fintype.card I + (Fintype.card A - 1) * k)) := calc
    _ = ∑ _i : I, (Fintype.card A) ^ 2 := by simp
    _ ≤ ∑ i : I, H * ∑ a : A, ∑ b : A, equalLabel v i a b :=
      Finset.sum_le_sum fun i _ => row_collision_lower v i
    _ = H * ∑ i : I, ∑ a : A, ∑ b : A, equalLabel v i a b := by
      rw [Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left H (collision_upper v h)
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := A))
  calc
    (Fintype.card I * Fintype.card A) * Fintype.card A =
        Fintype.card I * (Fintype.card A) ^ 2 := by rw [pow_two, mul_assoc]
    _ ≤ H * (Fintype.card A * (Fintype.card I + (Fintype.card A - 1) * k)) := htotal
    _ = _ := by ac_rfl

#print axioms literalCollisionBound

end DG29
