import Andreev.Projection
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.PushNeg
import Mathlib.Tactic.Ring

namespace Andreev.Cuts

theorem avoid_all {X Y : Type} [Fintype X] [Fintype Y]
    (bad : X → Y → Prop) [∀ x, DecidablePred (bad x)]
    (a b : ℕ) (rows : Fintype.card X ≤ a)
    (col : ∀ x, Fintype.card {y // bad x y} ≤ b)
    (small : a * b < Fintype.card Y) : ∃ y, ∀ x, ¬bad x y := by
  classical
  by_contra noGood
  push_neg at noGood
  let forget : (Σ x, {y // bad x y}) → Y := fun p => p.2.val
  have covers : Function.Surjective forget := by
    intro y
    obtain ⟨x, hx⟩ := noGood y
    exact ⟨⟨x, ⟨y, hx⟩⟩, rfl⟩
  have bound : Fintype.card Y ≤ a * b := calc
    Fintype.card Y ≤ Fintype.card (Σ x, {y // bad x y}) :=
      Fintype.card_le_of_surjective forget covers
    _ = ∑ x, Fintype.card {y // bad x y} := Fintype.card_sigma
    _ ≤ ∑ _x : X, b := Finset.sum_le_sum fun x _ => col x
    _ = Fintype.card X * b := by simp
    _ ≤ a * b := Nat.mul_le_mul_right b rows
  exact (not_le_of_gt small) bound

theorem draw_room (n : ℕ) (hn : 0 < n) :
    3 ^ (6 * n) * ((4 * n) ^ (18 * n) * (6 * n) ^ (18 * n)) <
      ((6 * n) ^ 6) ^ (6 * n) := by
  have constant : 3 * (4 : ℕ) ^ 3 < 6 ^ 3 := by decide
  have scaled := Nat.mul_lt_mul_of_pos_right constant
    (show 0 < (6 * n) ^ 3 * n ^ 3 by positivity)
  have bases : 3 * ((4 * n) ^ 3 * (6 * n) ^ 3) < (6 * n) ^ 6 := calc
    3 * ((4 * n) ^ 3 * (6 * n) ^ 3) =
        (3 * 4 ^ 3) * ((6 * n) ^ 3 * n ^ 3) := by ring
    _ < 6 ^ 3 * ((6 * n) ^ 3 * n ^ 3) := scaled
    _ = (6 * n) ^ 6 := by ring
  have exponent : 18 * n = 3 * (6 * n) := by omega
  rw [exponent, pow_mul (4 * n) 3 (6 * n), pow_mul (6 * n) 3 (6 * n),
    ← mul_pow ((4 * n) ^ 3) ((6 * n) ^ 3), ← mul_pow]
  exact Nat.pow_lt_pow_left bases (show 6 * n ≠ 0 by omega)

end Andreev.Cuts

#print axioms Andreev.Cuts.avoid_all
#print axioms Andreev.Cuts.draw_room
