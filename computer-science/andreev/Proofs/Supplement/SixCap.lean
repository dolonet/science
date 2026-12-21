import Cutoff
import Andreev.Padding

namespace Andreev.Six

open DG285.Plane

theorem cutoff : johnson (2^20) = 114 := by
  obtain ⟨cert,largest⟩ := maximal (q := 2^20) (by decide)
  apply le_antisymm
  · by_contra! h
    let d := johnson (2^20)
    have hd : 115 ≤ d := h
    have low : 2^20 ≤ 20 * (4*d^2) :=
      (show 2^20 ≤ 20 * (4 * 115^2) by decide).trans
        (Nat.mul_le_mul_left 20 (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hd 2)))
    change (2^20)^ (4*d^2) < 2^(2^20) at cert
    rw [← pow_mul] at cert
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) low)) cert
  · apply largest
    change (2^20)^ (4*114^2) < 2^(2^20)
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by decide)

theorem padding {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K = 2^20) (U : Finset K) (S : K → Set K)
    (room : U.card + 25 ≤ 2^20) :
    ∃ Z : Finset K, Disjoint U Z ∧ Z.card = 25 ∧
      Nonempty ({P // Old U S 89 P} ≃ {H // Padded U Z S (johnson (Fintype.card K)) H}) := by
  rw [hq,cutoff]
  exact exists_padding U S (by decide : 89 ≤ 114) (by omega)

#print axioms Andreev.Six.cutoff
#print axioms Andreev.Six.padding

end Andreev.Six
