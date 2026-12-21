import TourCost

namespace Andreev.ShortTour

open Andreev.VNP

theorem verifier_square {M d B : ℕ} (hm : 0 < M) (hb : 0 < B) (hd : d ≤ 4 * B)
    (base : B^4 = 2^d) (cap : 2^d ≤ 16*M) :
    verifierCost M d B ≤ 100000000000 * M^2 := by
  have b₂ : B ≤ B^2 := by
    simpa only [pow_two] using Nat.le_mul_of_pos_left B hb
  have bpos : 0 < B^2 := by positivity
  have b₄ : B^2 ≤ B^4 := pow_le_pow_right' hb (by decide)
  have width : (B+1)^2 ≤ 4 * B^2 := by
    calc
      _ ≤ (2 * B)^2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  have rounds : d^2 ≤ 16 * B^2 := by
    calc
      _ ≤ (4 * B)^2 := Nat.pow_le_pow_left hd _
      _ = _ := by ring
  have slots : slotCount d ≤ 136 * B^2 * 2^d := by
    unfold slotCount
    calc
      _ ≤ (17 * B^2) * (2^d * (2 * 4)) := by
        exact Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have stamp : stampCost (slotCount d) B ≤ 1 + 952 * (2^d * B^4) := by
    have stampWidth : 1 + B * (1 + B * 3 + 1) + 1 ≤ 7 * B^2 := by
      nlinarith
    unfold stampCost
    calc
      _ ≤ 1 + (136 * B^2 * 2^d) * (7 * B^2) :=
        Nat.add_le_add_left (Nat.mul_le_mul slots stampWidth) _
      _ = _ := by ring
  have qWidth : 1 ≤ 2^d * B^2 := by
    have : 0 < 2^d * B^2 := by positivity
    omega
  have steps : stepCost d B ≤ 1 + 1280048 * (2^d * B^4) := by
    have inner : 20000 * (B+1)^2 + 1 ≤ 20000 * (4 * B^2) + B^2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ width) (by omega)
    unfold stepCost
    calc
      _ ≤ 1 + (16 * B^2) * (2^d * B^2 + 2^d * (20000 * (4 * B^2) + B^2) +
        2^d * B^2) := by
        exact Nat.add_le_add_left (Nat.mul_le_mul rounds
          (Nat.add_le_add (Nat.add_le_add qWidth (Nat.mul_le_mul_left _ inner)) qWidth)) _
      _ = _ := by ring
  have table : slotCount d * B ≤ 136 * (2^d * B^4) := by
    calc
      _ ≤ (136 * B^2 * 2^d) * B^2 := Nat.mul_le_mul slots b₂
      _ = _ := by ring
  have scan : 100000 * 2^d * (B+1)^2 ≤ 400000 * (2^d * B^4) := by
    calc
      _ ≤ 100000 * 2^d * (4 * B^4) :=
        Nat.mul_le_mul_left _ (width.trans (Nat.mul_le_mul_left _ b₄))
      _ = _ := by ring
  have q_le : 2^d ≤ 2^d * B^4 := Nat.le_mul_of_pos_right _ (by positivity)
  have square : 2^d * B^4 ≤ 256 * M^2 := by
    calc
      _ = (2^d)^2 := by rw [base, pow_two]
      _ ≤ (16*M)^2 := Nat.pow_le_pow_left cap _
      _ = _ := by ring
  have m₂ : 0 < M^2 := by positivity
  simp only [verifierCost, passCost, ← pow_two]
  omega

#print axioms Andreev.ShortTour.verifier_square

end Andreev.ShortTour
