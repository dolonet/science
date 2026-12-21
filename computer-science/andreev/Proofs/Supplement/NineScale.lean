import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.PrimitiveElement

namespace Andreev.Trace.Nine

/-- A field of order `3^9` has an element of degree nine over its prime field. -/
theorem degree_nine {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra (ZMod 3) K]
    (hq : Fintype.card K = 3 ^ 9) : ∃ c : K, (minpoly (ZMod 3) c).natDegree = 9 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard := card_eq_pow_finrank (K := ZMod 3) (V := K)
  rw [ZMod.card, hq] at hcard
  have hdim : FiniteDimensional.finrank (ZMod 3) K = 9 :=
    Nat.pow_right_injective (by decide : 1 < 3) hcard.symm
  obtain ⟨c, hc⟩ := Field.exists_primitive_element_of_finite_top (ZMod 3) K
  exact ⟨c, ((Field.primitive_element_iff_minpoly_natDegree_eq (ZMod 3) c).mp hc).trans hdim⟩

end Andreev.Trace.Nine

#print axioms Andreev.Trace.Nine.degree_nine
