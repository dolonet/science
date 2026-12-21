import FractionPool

open Polynomial Andreev.CubicFiber

namespace Andreev.Bit

variable {E T I : Type*} [Field E] [Fintype E] [Fintype I]

/-- Orbit representatives and row assignments, including any unused orbits. -/
structure OrbitRows {I : Type*} [Fintype I] (y : T → E) where
  a : E
  a_ne_zero : a ≠ 0
  x : I → E
  x_ne_zero : ∀ k, x k ≠ 0
  x_ne_pole : ∀ k, x k ≠ a
  moved : ∀ k, tau a (x k) ≠ x k
  distinct_orbits : ∀ k l,
    (x k = x l ∨ x k = tau a (x l) ∨ x k = tau a (tau a (x l))) → k = l
  i : T → I
  row_orbit : ∀ j, y j = x (i j) ∨ y j = tau a (x (i j)) ∨
    y j = tau a (tau a (x (i j)))

theorem OrbitRows.pairs {y : T → E} (s : OrbitRows (I := I) y) :
    2 * Fintype.card I ≤ Fintype.card E := by
  let f : I ⊕ I → E := Sum.elim s.x (tau s.a ∘ s.x)
  have no (i j) (h : s.x i = tau s.a (s.x j)) : False := by
    have := s.distinct_orbits i j (.inr (.inl h))
    subst j
    exact s.moved i h.symm
  have inj : Function.Injective f := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (s.distinct_orbits i j (.inl he))
    · exact (no i j he).elim
    · exact (no j i he.symm).elim
    · change tau s.a (s.x i) = tau s.a (s.x j) at he
      have hh := congrArg (fun z => tau s.a (tau s.a z)) he
      dsimp only at hh
      rw [tau_tau_tau s.a_ne_zero (s.x_ne_zero i) (s.x_ne_pole i),
          tau_tau_tau s.a_ne_zero (s.x_ne_zero j) (s.x_ne_pole j)] at hh
      exact congrArg Sum.inr (s.distinct_orbits i j (.inl hh))
  simpa only [two_mul, Fintype.card_sum] using Fintype.card_le_of_injective f inj

theorem OrbitRows.slots {y : T → E} (s : OrbitRows (I := I) y) {b : ℕ}
    (h : 2 * (3 * b + 4) ≤ Fintype.card E) :
    3 * (Fintype.card I + b) ≤ 2 * Fintype.card E - 2 := by
  have := s.pairs
  omega

theorem twice_degree {p h c : ℕ} (hp : 1 < p) (hh : 0 < h)
    (hc : c ≤ p^((h-1)/2)) : 2*c ≤ p^h := by
  calc
    _ ≤ p^((h-1)/2) * p := by rw [mul_comm]; exact Nat.mul_le_mul hc hp
    _ ≤ p^h := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)

#print axioms OrbitRows.pairs
#print axioms OrbitRows.slots
#print axioms twice_degree

end Andreev.Bit
