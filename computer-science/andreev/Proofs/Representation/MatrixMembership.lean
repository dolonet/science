import MatrixWitness

namespace Andreev.Bit

open DG285.Membership.FieldInput Andreev.Projection

def matrixExists (u : FieldScope) (nz : Bool) (k : ℕ → ℕ) (x : List Bool) : Prop :=
  ∃ w, matrixWitness u nz k x w

noncomputable def matrixCount (u : FieldScope) (nz : Bool) (k : ℕ → ℕ) (x : List Bool) : ℕ :=
  Nat.card {w // matrixWitness u nz k x w}

variable {u : FieldScope} {nz : Bool} {k : ℕ → ℕ} {x : List Bool}

theorem MatrixData.exists_iff (t : MatrixData) [Fact (Irreducible t.f)] (good : u.includes nz t.raw) :
    matrixExists u nz k t.raw.serialize ↔
      ∃ g : BoundedPolynomial (AdjoinRoot t.f) (k (Q t.f)), Eligible (index t.f t.hm) t.M nz g := by
  let e := t.witnessEquiv good k
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨_,(e.symm ⟨w,hw⟩).property⟩
  · rintro ⟨g,hg⟩
    exact ⟨_,(e ⟨g,hg⟩).property⟩

theorem MatrixData.count_eq (t : MatrixData) [Fact (Irreducible t.f)] (good : u.includes nz t.raw) :
    matrixCount u nz k t.raw.serialize =
      Nat.card {g : BoundedPolynomial (AdjoinRoot t.f) (k (Q t.f)) //
        Eligible (index t.f t.hm) t.M nz g} :=
  Nat.card_congr (t.witnessEquiv good k).symm

theorem malformed_matrix (k : ℕ → ℕ)
    (bad : ¬ ∃ r : RawMatrix, r.serialize = x ∧ u.includes nz r ∧ r.valid) :
    ¬ matrixExists u nz k x ∧ matrixCount u nz k x = 0 := by
  have none : ¬ matrixExists u nz k x := by
    rintro ⟨_,r,h,g,a⟩
    exact bad ⟨r,h,g,RawMatrix.accept_valid a⟩
  haveI : IsEmpty {w // matrixWitness u nz k x w} := ⟨fun b => none ⟨_,b.property⟩⟩
  exact ⟨none,by simp [matrixCount]⟩

/-- Membership for each field restriction and each mode. The same
verifier after padding uses exactly one more choice bit than input bits. -/
theorem matrix_membership (u : FieldScope) (nz : Bool)
    (cap : WordTime marks (fun q => marks (k q))) (hk : ∀ q, 1 < q → k q < q) :
    InNP (matrixExists u nz k) ∧ InSharpP (matrixCount u nz k) := by
  apply VerifierTime.classes (R := matrixWitness u nz k) (p := Polynomial.X)
    (matrixWitness_time u nz cap)
  intro x w h
  rw [Polynomial.eval_X]
  exact matrixWitness_length h hk

#print axioms matrixExists
#print axioms matrixCount
#print axioms MatrixData.exists_iff
#print axioms MatrixData.count_eq
#print axioms malformed_matrix
#print axioms matrix_membership

end Andreev.Bit
