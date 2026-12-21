import FieldTower
import OrbitPool
import TraceControls

namespace Andreev.Bit

open DG29.TraceControls Andreev.Two

theorem binary_char_of_order {K : Type} [Field K] [Fintype K] {m : ℕ}
    (h : Fintype.card K = 4 ^ m) : CharP K 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).2
  have hp := CharP.cast_card_eq_zero K
  rw [h, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat] at hp
  by_contra hne
  exact pow_ne_zero (2 * m) hne hp

/-- The order of the ambient field determines a compatible binary square-field tower. -/
theorem binary_square {K : Type} [Field K] [Fintype K] [Algebra Bit K] {m : ℕ}
    (h : Fintype.card K = 4 ^ m) :
    ∃ a : Algebra (GaloisField 2 m) K, letI := a
      IsScalarTower Bit (GaloisField 2 m) K ∧
        Nonempty (SquareField (GaloisField 2 m) K) ∧ Fintype.card (GaloisField 2 m) = 2 ^ m := by
  letI : CharP K 2 := binary_char_of_order h
  have hm : m ≠ 0 := by
    rintro rfl
    simpa [h] using (Fintype.one_lt_card (α := K))
  have hOrder : Fintype.card K = (2 ^ m) ^ 2 := by
    rw [h, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul, Nat.mul_comm 2 m]
  letI : Algebra (GaloisField 2 m) K :=
    (DG29.subfieldMap 2 m 2 (by rw [hOrder, pow_mul])).toAlgebra
  have hBase := GaloisField.card 2 m hm
  refine ⟨inferInstance, ?_, squareField (hOrder.trans (congrArg (· ^ 2) hBase).symm), hBase⟩
  apply IsScalarTower.of_algebraMap_eq
  intro b
  conv_lhs => rw [← ZMod.natCast_zmod_val b]
  conv_rhs => rw [← ZMod.natCast_zmod_val b]
  simp only [map_natCast]

#print axioms Andreev.Bit.binary_char_of_order
#print axioms Andreev.Bit.binary_square

end Andreev.Bit
