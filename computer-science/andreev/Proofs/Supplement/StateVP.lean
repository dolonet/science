import StateCost

namespace Andreev.RowState

open Andreev.VNP Andreev.Projection MvPolynomial

attribute [local instance] boundedPolynomialFintype

theorem degree_bound (K R : Type) [Field K] [Fintype K] [CommSemiring R] [Nontrivial R] (k : ℕ) :
    (nisanWigderson K R k).totalDegree ≤ Fintype.card K := by
  classical
  unfold nisanWigderson
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le ?_)
  intro P _
  refine (totalDegree_finset_prod _ _).trans ?_
  calc
    _ ≤ ∑ _x : K, 1 := Finset.sum_le_sum fun _ _ => (totalDegree_X _).le
    _ = _ := by simp

/-- Bounded redundancy and polynomial field order give a VP family.
The coefficient field is independent of every indexing field. -/
theorem bounded_redundancy (R : Type) [Field R] (K : ℕ → Type)
    [∀ i, Field (K i)] [∀ i, Fintype (K i)] (k : ℕ → ℕ)
    (hk : ∀ i, k i < Fintype.card (K i)) {a b d : ℕ}
    (order : ∀ i, Fintype.card (K i) ≤ a * (i+1)^b)
    (gap : ∀ i, Fintype.card (K i) - k i - 1 ≤ d) :
    ∃ c e : ℕ, ∀ i,
      Fintype.card (K i × K i) ≤ c*(i+1)^e ∧
      (nisanWigderson (K i) R (k i)).totalDegree ≤ c*(i+1)^e ∧
      CircuitSize (c*(i+1)^e) (nisanWigderson (K i) R (k i)) := by
  refine ⟨6*a^(d+2), b*(d+2),fun i => ?_⟩
  let q := Fintype.card (K i)
  have hq : 0 < q := Fintype.card_pos
  have bound (j : ℕ) (hj : j ≤ d+2) :
      6*q^j ≤ 6*a^(d+2) * (i+1)^(b*(d+2)) := by
    calc
      _ ≤ 6 * (a*(i+1)^b)^(d+2) := Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right hq hj).trans (Nat.pow_le_pow_left (order i) _))
      _ = _ := by rw [mul_pow,← pow_mul,mul_assoc]
  have two := bound 2 (by omega)
  rw [Fintype.card_prod]
  refine ⟨le_trans ?_ two,(degree_bound _ _ _).trans ?_,(high_circuit _ _ (hk i)).mono
    (bound _ (Nat.add_le_add_right (gap i) 2))⟩
  · change q*q ≤ 6*q^2
    rw [sq]
    exact Nat.le_mul_of_pos_left _ (by decide : 0 < 6)
  · have one := bound 1 (by omega)
    rw [pow_one] at one
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 6)).trans one

#print axioms Andreev.RowState.degree_bound
#print axioms Andreev.RowState.bounded_redundancy

end Andreev.RowState
