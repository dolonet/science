import GivenSquare
import FieldTower

namespace Andreev.OddPack

open Andreev.Two

theorem prime_char_of_order {K : Type} [Field K] [Fintype K] {p a : ℕ} [hp : Fact p.Prime]
    (card : Fintype.card K = p ^ a) : CharP K p := by
  apply (CharP.charP_iff_prime_eq_zero hp.out).2
  have h := CharP.cast_card_eq_zero K
  rw [card, Nat.cast_pow] at h
  by_contra hne
  exact pow_ne_zero a hne h

/-- A field of order p^(2a) admits a square-field tower over the canonical field of order p^a. -/
theorem tower_of_order {K : Type} [Field K] [Fintype K] {p a : ℕ} [Fact p.Prime]
    (card : Fintype.card K = p ^ (a * 2)) :
    ∃ b : Algebra (GaloisField p a) K, letI := b
      Nonempty (SquareField (GaloisField p a) K) ∧ Fintype.card (GaloisField p a) = p ^ a := by
  letI : CharP K p := prime_char_of_order card
  have ha : a ≠ 0 := by
    rintro rfl
    simpa [card] using (Fintype.one_lt_card (α := K))
  let b := (DG29.subfieldMap p a 2 card).toAlgebra
  letI := b
  have hBase := GaloisField.card p a ha
  have hSquare : Fintype.card K = Fintype.card (GaloisField p a) ^ 2 := by
    rw [card, hBase, pow_mul]
  exact ⟨b, squareField hSquare, hBase⟩

#print axioms Andreev.OddPack.prime_char_of_order
#print axioms Andreev.OddPack.tower_of_order

end Andreev.OddPack
