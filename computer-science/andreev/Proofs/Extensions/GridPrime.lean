import FieldTower

namespace Andreev.Lines

theorem grid_prime {K : Type} [Field K] [Fintype K] (p h : ℕ) [hp : Fact p.Prime]
    (card : Fintype.card K = p ^ h) : CharP K p := by
  apply (CharP.charP_iff_prime_eq_zero hp.out).2
  have castCard := CharP.cast_card_eq_zero K
  rw [card, Nat.cast_pow] at castCard
  by_contra hne
  exact pow_ne_zero h hne castCard

#print axioms Andreev.Lines.grid_prime

end Andreev.Lines
