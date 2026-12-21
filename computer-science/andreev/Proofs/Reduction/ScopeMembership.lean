import MatrixMembership

namespace Andreev.Bit

open DG285.Membership.FieldInput Andreev.Projection

private theorem matrixWitness_scope_length {u : FieldScope} {nz : Bool} {k : ℕ → ℕ}
    {x w : List Bool} (h : matrixWitness u nz k x w)
    (hk : ∀ t : MatrixData, u.allowed t.raw → Irreducible t.f → k (Q t.f) < Q t.f) :
    w.length ≤ x.length := by
  obtain ⟨r,rfl,good,t,hi,rfl,hw⟩ := h
  letI := hi
  apply Nat.le_trans _ t.raw.cells_le
  rw [acceptTape_length _ hw]
  simp only [MatrixData.raw,List.length_ofFn]
  exact Nat.mul_le_mul_right _ (hk t good.1 hi.out)

private theorem scope_membership (u : FieldScope) (nz : Bool) {k : ℕ → ℕ}
    (cap : WordTime marks (fun q => marks (k q)))
    (hk : ∀ t : MatrixData, u.allowed t.raw → Irreducible t.f → k (Q t.f) < Q t.f) :
    InNP (matrixExists u nz k) ∧ InSharpP (matrixCount u nz k) := by
  apply VerifierTime.classes (R := matrixWitness u nz k) (p := Polynomial.X)
    (matrixWitness_time u nz cap)
  intro x w h
  rw [Polynomial.eval_X]
  exact matrixWitness_scope_length h hk

theorem powers_membership (p : ℕ) (nz : Bool) {k : ℕ → ℕ}
    (cap : WordTime marks (fun q => marks (k q))) (hk : ∀ h : ℕ, 0 < h → k (p^h) < p^h) :
    InNP (matrixExists (.powers p) nz k) ∧ InSharpP (matrixCount (.powers p) nz k) := by
  apply scope_membership (.powers p) nz cap
  intro t allowed hi
  change t.p = p at allowed
  have hd : 0 < t.f.natDegree := Nat.pos_of_ne_zero fun e =>
    hi.not_unit ((t.hm.natDegree_eq_zero_iff_eq_one.mp e).symm ▸ isUnit_one)
  simpa [Q,allowed] using hk t.f.natDegree hd

theorem primes_membership (nz : Bool) {k : ℕ → ℕ}
    (cap : WordTime marks (fun q => marks (k q))) (hk : ∀ q : ℕ, q.Prime → k q < q) :
    InNP (matrixExists .primes nz k) ∧ InSharpP (matrixCount .primes nz k) := by
  apply scope_membership .primes nz cap
  intro t allowed _
  change t.f.natDegree = 1 at allowed
  simpa [Q,allowed] using hk t.p t.hp.out

#print axioms Andreev.Bit.powers_membership
#print axioms Andreev.Bit.primes_membership

end Andreev.Bit
