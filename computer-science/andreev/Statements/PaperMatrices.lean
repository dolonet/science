import MatrixMembership

namespace Andreev.Paper

open Andreev.Bit DG285.Membership.FieldInput Andreev.Projection

/-- The answers on serialized matrices count the polynomials themselves.
In nonzero mode the scope requires zero in each list and Eligible excludes
the zero polynomial. Out-of-scope and malformed strings receive no witnesses. -/
structure MatrixMeaning (u : FieldScope) (nz : Bool) (k : ℕ → ℕ) : Prop where
  exists_iff : ∀ (t : MatrixData) [Fact (Irreducible t.f)], u.includes nz t.raw →
    (matrixExists u nz k t.raw.serialize ↔
      ∃ g : BoundedPolynomial (AdjoinRoot t.f) (k (Q t.f)), Eligible (index t.f t.hm) t.M nz g)
  count_eq : ∀ (t : MatrixData) [Fact (Irreducible t.f)], u.includes nz t.raw →
    matrixCount u nz k t.raw.serialize =
      Nat.card {g : BoundedPolynomial (AdjoinRoot t.f) (k (Q t.f)) //
        Eligible (index t.f t.hm) t.M nz g}
  invalid : ∀ x, (¬∃ r : RawMatrix, r.serialize = x ∧ u.includes nz r ∧ r.valid) →
    ¬matrixExists u nz k x ∧ matrixCount u nz k x = 0

theorem matrixMeaning (u : FieldScope) (nz : Bool) (k : ℕ → ℕ) :
    MatrixMeaning u nz k :=
  ⟨fun t _ good => t.exists_iff good, fun t _ good => t.count_eq good,
    fun _ bad => malformed_matrix k bad⟩

#print axioms matrixMeaning

end Andreev.Paper
