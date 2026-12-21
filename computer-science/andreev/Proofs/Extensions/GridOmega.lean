import FieldTower

namespace Andreev.Lines

open Polynomial

/-- The quadratic subfield contains a point moved by the base Frobenius. -/
theorem grid_omega {K : Type} [Field K] [Fintype K] (p m r : ℕ) [hp : Fact p.Prime] [CharP K p]
    (hm : m ≠ 0) (card : Fintype.card K = (p^m)^(2*r)) :
    ∃ w : K, w^(p^m) ≠ w ∧ (w^(p^m))^(p^m) = w := by
  let L := GaloisField p (m * 2)
  let emb : L →+* K := DG29.subfieldMap p (m * 2) r (by
    rw [card, ← pow_mul, Nat.mul_assoc])
  have cardL : Fintype.card L = p^(m*2) :=
    GaloisField.card p (m * 2) (by omega)
  let f : L[X] := X^(p^m) - X
  have hf : f ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero L hm hp.out.one_lt
  have hdeg : f.natDegree < Fintype.card L := by
    change (X^(p^m) - X : L[X]).natDegree < Fintype.card L
    rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq L hm hp.out.one_lt, cardL]
    exact Nat.pow_lt_pow_right hp.out.one_lt (by omega)
  have moved : ∃ a : L, a^(p^m) ≠ a := by
    by_contra! fixed
    apply hf
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero f Function.injective_id _ hdeg
    intro a
    simp [f, fixed a]
  obtain ⟨a, ha⟩ := moved
  have ha₂ : (a^(p^m))^(p^m) = a := by
    rw [← pow_mul, ← pow_add, ← Nat.mul_two, ← cardL]
    exact FiniteField.pow_card a
  refine ⟨emb a, ?_, ?_⟩
  · simpa only [map_pow] using (fun h => ha (emb.injective h) :
      emb (a^(p^m)) ≠ emb a)
  · simpa only [map_pow] using congrArg emb ha₂

end Andreev.Lines

#print axioms Andreev.Lines.grid_omega
