import PlacedGraph
import CircuitGraphs

namespace Andreev.Network

open DG285.Grid DG285.Plane Andreev.Comparison Andreev.CubicFiber DG29.NW

/-- This predicate has no polynomials or assumptions on the existence
of tables. The addresses and all copy edges are part of the placement. -/
def Placed {V E : Type} {n : ℕ} (H : Graph V E (Fin n)) (p k : ℕ) [Fact p.Prime] : Prop :=
  5 ≤ p ∧ k ≤ p / 3 ∧
  ∃ (I J T : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype T) (x : T ↪ ZMod p)
    (left : SideData (I := I) x) (right : SideData (I := J) x)
    (_ : CopyMap H (tail left.i J) (head I right.i)) (D : ℕ),
    0 < D ∧ D ≤ k ∧ 6 * (Fintype.card T - 1) ≤ D ∧
    (200 : ℝ) * (D : ℝ) ≤ Real.sqrt p

theorem Placed.represented {V E : Type} {n : ℕ} {H : Graph V E (Fin n)}
    {p k : ℕ} [Fact p.Prime] (h : Placed H p k) : Represented H (ZMod p) k := by
  obtain ⟨hp, hk, I, J, T, i, j, t, x, left, right, M, D, hD, hd, hn, hsmall⟩ := h
  exact represented_of_placement x.injective left right M hp k D hk hD hd hn hsmall

/-- A sufficient geometric premise for prime-field representations. -/
def UniformPlacement (k : ℕ → ℕ) : Prop :=
  ∃ A d : ℕ, ∀ {V E : Type} [Fintype V] [Fintype E] {n : ℕ} (H : Graph V E (Fin n))
    (p : ℕ) [Fact p.Prime],
    A * (Fintype.card V + Fintype.card E + 1)^d ≤ p → Placed H p (k p)

theorem prime_lists_of_placement {k : ℕ → ℕ} (h : UniformPlacement k) :
    PrimeListRepresentation k := by
  obtain ⟨A, d, h⟩ := h
  refine ⟨A * 2021^d, d, ?_⟩
  intro s n c j hj
  obtain ⟨V, E, v, e, H, size, models⟩ := circuit_graph c
  apply witness_of_graph H c models
  apply Placed.represented
  apply h
  rw [mul_assoc, ← mul_pow] at hj
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hj

#print axioms Placed.represented
#print axioms prime_lists_of_placement

end Andreev.Network
