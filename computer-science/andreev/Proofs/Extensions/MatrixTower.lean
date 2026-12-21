import OddTower
import OrbitField

namespace Andreev.MatrixGate

open Andreev.Subfield

/-- Realize a field of order p^(a*r) as a degree-r extension of the field of order p^a. -/
theorem tower_of_order {K : Type} [Field K] [Fintype K] {p a r : ℕ} [Fact p.Prime]
    (hr : 2 ≤ r) (card : Fintype.card K = p ^ (a * r)) :
    ∃ b : Algebra (GaloisField p a) K, letI := b
      Nonempty (Extension (GaloisField p a) K r) ∧ Fintype.card (GaloisField p a) = p ^ a := by
  letI : CharP K p := Andreev.OddPack.prime_char_of_order card
  have ha : a ≠ 0 := by
    rintro rfl
    simpa [card] using (Fintype.one_lt_card (α := K))
  let b := (DG29.subfieldMap p a r card).toAlgebra
  letI := b
  have hBase := GaloisField.card p a ha
  have hTower : Fintype.card K = Fintype.card (GaloisField p a) ^ r := by
    rw [card, hBase, pow_mul]
  exact ⟨b, extension hr hTower, hBase⟩

#print axioms Andreev.MatrixGate.tower_of_order

end Andreev.MatrixGate
