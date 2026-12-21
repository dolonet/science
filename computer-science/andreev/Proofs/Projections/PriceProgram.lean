import PriceLinear
import PriceFactors

namespace Andreev.VNP

variable {V A R : Type} [Field R] {n D : ℕ} {x : Fin n → MvPolynomial (V ⊕ A) R}

def price (n D : ℕ) := 1 + n * stepPrice n D

theorem price_mono {m : ℕ} (hm : n ≤ m) : price n D ≤ price m D :=
  Nat.add_le_add_left (Nat.mul_le_mul hm (stepPrice_mono hm)) 1

theorem price_step (n D : ℕ) : price n D + stepPrice n D ≤ price (n+1) D := by
  unfold price
  rw [add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (stepPrice_mono (Nat.le_succ n))) _

/-- Each new gate adds to the size of the verifier for its prefix. -/
theorem Positive.priced (h : Positive (V ⊕ A) R x) (D : ℕ) :
    Priced x D (price n D) := by
  induction h with
  | start x => rw [show price 0 D = 1 by simp [price]]; exact Priced.start x
  | zero _ ih => refine Priced.mono ?_ (price_step _ _); exact ih.zero
  | input p v ih => refine Priced.mono ?_ (price_step _ _); exact (ih.input p v)
  | lin p i j a b ih => refine Priced.mono ?_ (price_step _ _); exact (ih.linear p i j a b)
  | mul p i j ih => refine Priced.mono ?_ (price_step _ _); exact (ih.mul p i j)

#print axioms price_mono
#print axioms price_step
#print axioms Positive.priced

end Andreev.VNP
