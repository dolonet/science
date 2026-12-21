import TourDigits

namespace Andreev.ShortTour

open Andreev.VNP

variable {B r : ℕ} {X I : Type} {u : X → I → Bool}

private theorem digit_test {a b : X → Fin (r + 1) → Fin B}
    (ha : Scanned u a) (hb : Scanned u b) (p : Fin B × Fin B → Prop) :
    Checks u (1 + 6 * B ^ 2) (fun x => p (a x 0, b x 0)) := by
  convert ((ha 0).pair (hb 0)).test p using 1
  simp [pow_two, Nat.mul_comm]

private theorem radix_lt_of_lt {p q i j : ℕ} (hi : i < B) (h : p < q) :
    B * p + i < B * q + j := by
  have hmul := Nat.mul_le_mul_left B (show p + 1 ≤ q by omega)
  rw [Nat.mul_succ] at hmul
  omega

private theorem radix_compare {p q i j : ℕ} (hi : i < B) (hj : j < B) :
    (B * p + i = B * q + j ↔ p = q ∧ i = j) ∧
    (B * p + i < B * q + j ↔ p < q ∨ (p = q ∧ i < j)) := by
  rcases lt_trichotomy p q with h | rfl | h
  · have := radix_lt_of_lt (j := j) hi h
    omega
  · omega
  · have := radix_lt_of_lt (j := i) hj h
    omega

private def compareSize (B : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => compareSize B r + compareSize B r + (1 + 6 * B ^ 2) + 2

private theorem digit_compare {a b : X → Fin r → Fin B}
    (ha : Scanned u a) (hb : Scanned u b) :
    Checks u (compareSize B r) (fun x => value r (a x) = value r (b x)) ∧
    Checks u (compareSize B r) (fun x => value r (a x) < value r (b x)) := by
  induction r with
  | zero =>
    exact ⟨Checks.const True |>.congr (by simp [value]),
      Checks.const False |>.congr (by simp [value])⟩
  | succ r ih =>
    obtain ⟨eqTail, ltTail⟩ := ih (scanned_tail ha) (scanned_tail hb)
    have eqHead := digit_test ha hb (fun z => z.1.val = z.2.val)
    have ltHead := digit_test ha hb (fun z => z.1.val < z.2.val)
    constructor
    · refine ((eqTail.and eqHead).congr (fun x => ?_)).mono ?_
      · exact (radix_compare (a x 0).isLt (b x 0).isLt).1.symm
      · simp only [compareSize]
        omega
    · refine ((ltTail.or (eqTail.and ltHead)).congr (fun x => ?_)).mono ?_
      · exact (radix_compare (a x 0).isLt (b x 0).isLt).2.symm
      · simp only [compareSize]
        omega

theorem digit_lt {a b : X → Fin r → Fin B}
    (hr : r ≤ 4) (ha : Scanned u a) (hb : Scanned u b) :
    Checks u (1000 * (B + 1) ^ 2) (fun x => value r (a x) < value r (b x)) := by
  refine (digit_compare ha hb).2.mono ?_
  interval_cases r <;> simp only [compareSize] <;> nlinarith [Nat.zero_le B, Nat.zero_le (B ^ 2)]

#print axioms Andreev.ShortTour.digit_lt

end Andreev.ShortTour
