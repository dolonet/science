import ScopeMembership
import NearSetup

namespace Andreev.Bit

open DG285.Membership.FieldInput Andreev.Projection

private theorem matrixWitness_cap {u : FieldScope} (nz : Bool) {k l : ℕ → ℕ}
    (eq : ∀ t : MatrixData, u.allowed t.raw → Irreducible t.f → k (Q t.f) = l (Q t.f)) :
    matrixWitness u nz k = matrixWitness u nz l := by
  funext x w
  apply propext
  constructor
  · rintro ⟨r, hr, good, t, hi, ht, hw⟩
    refine ⟨r, hr, good, t, hi, ht, ?_⟩
    cases ht
    simpa only [MatrixData.accept, eq t good.1 hi.out] using hw
  · rintro ⟨r, hr, good, t, hi, ht, hw⟩
    refine ⟨r, hr, good, t, hi, ht, ?_⟩
    cases ht
    simpa only [MatrixData.accept, eq t good.1 hi.out] using hw

theorem cap_at_primes {k l : ℕ → ℕ} (nz : Bool)
    (eq : ∀ q : ℕ, q.Prime → k q = l q) :
    matrixWitness .primes nz k = matrixWitness .primes nz l := by
  apply matrixWitness_cap nz
  intro t allowed _
  change t.f.natDegree = 1 at allowed
  simpa [Q, allowed] using eq t.p t.hp.out

theorem cap_at_powers {k l : ℕ → ℕ} (p : ℕ) (nz : Bool)
    (eq : ∀ h : ℕ, 0 < h → k (p^h) = l (p^h)) :
    matrixWitness (.powers p) nz k = matrixWitness (.powers p) nz l := by
  apply matrixWitness_cap nz
  intro t allowed hi
  change t.p = p at allowed
  have hd : 0 < t.f.natDegree := Nat.pos_of_ne_zero fun e =>
    hi.not_unit ((t.hm.natDegree_eq_zero_iff_eq_one.mp e).symm ▸ isUnit_one)
  simpa [Q, allowed] using eq t.f.natDegree hd

#print axioms Andreev.Bit.cap_at_primes
#print axioms Andreev.Bit.cap_at_powers

end Andreev.Bit
