import PriceBound
import PriceOutput
import FormulaMembership
import ExtWindow
import PrimeWindow

namespace Andreev.VNP

open DG29.NW Andreev.Network Andreev.Projection

/-- Circuit VNP completeness under nonuniform polynomially bounded projections
over the given coefficient field. -/
def Complete {R : Type} [Field R] {U : ℕ → Type} [∀ i, Fintype (U i)]
    (p : ∀ i, MvPolynomial (U i) R) : Prop :=
  CircuitVNP R U p ∧ ∀ {V : ℕ → Type} [∀ i, Fintype (V i)]
    (f : ∀ i, MvPolynomial (V i) R), CircuitVNP R V f → PProjection p f

theorem window_complete (R : Type) [Field R]
    (K : ℕ → Type) [∀ j, Field (K j)] [∀ j, Fintype (K j)]
    (k : ℕ → ℕ) (below : ∀ j, k (Fintype.card (K j)) < Fintype.card (K j))
    (idx : ∀ j, j ≤ Fintype.card (K j))
    (w : DegreeWindow (fun j => Fintype.card (K j)) k)
    (mem : FormulaVNP R (fun j => K j × K j)
      (fun j => nisanWigderson (K j) R (k (Fintype.card (K j))))) :
    Complete (fun j => nisanWigderson (K j) R (k (Fintype.card (K j)))) := by
  refine ⟨formula_membership mem, ?_⟩
  intro V _ f hf
  obtain ⟨c,d,h⟩ := hf
  obtain ⟨B,t,hb⟩ := family_price c d
  exact witness_window (p := f) (B := B) (d := t)
    (fun i => (certificate_sum (h i).2).mono (hb i)) K below idx w

theorem prime_complete (R : Type) [Field R] (k : ℕ → ℕ)
    (hk : ∀ j, k (primeAt j) < primeAt j) (window : DegreeWindow primeAt k) :
    Complete (PrimeNW R k) := by
  have card : (fun j => Fintype.card (primeIndex j)) = primeAt := by
    funext j
    exact ZMod.card _
  have small : ∀ j, j ≤ primeAt j := by
    intro j
    have h : j + 1 ≤ primeAt j :=
      Nat.le_nth (fun hf => False.elim (Nat.infinite_setOf_prime hf))
    exact Nat.le_of_succ_le h
  have same : (fun j => nisanWigderson (primeIndex j) R (k (Fintype.card (primeIndex j)))) =
      PrimeNW R k := by
    funext j
    unfold PrimeNW
    rw [show Fintype.card (primeIndex j) = primeAt j from congrFun card j]
  rw [← same]
  apply window_complete R primeIndex k
  · intro j
    rw [show Fintype.card (primeIndex j) = primeAt j from congrFun card j]
    exact hk j
  · intro j
    exact (small j).trans (congrFun card j).symm.le
  · rwa [card]
  · rw [same]
    exact (prime_NW_HC_window R k hk window).1

theorem extension_complete (p : ℕ) [Fact p.Prime] (R : Type) [Field R] (k : ℕ → ℕ)
    (hk : ∀ j, k (Fintype.card (extIndex p j)) < Fintype.card (extIndex p j))
    (window : DegreeWindow (fun j => Fintype.card (extIndex p j)) k) :
    Complete (ExtNW p R k) :=
  window_complete R (extIndex p) k hk
    (fun j => (Nat.le_add_right j 3).trans (power_bound p j).1) window
    (ext_NW_HC_window p R k hk window).1

#print axioms window_complete
#print axioms prime_complete
#print axioms extension_complete

end Andreev.VNP
