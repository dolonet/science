import ZeroClasses

namespace Andreev.Bit

open Andreev.Projection DG285.Membership.FieldInput DG285.Plane

noncomputable def MatrixData.evalNW (t : MatrixData) (irr : Irreducible t.f)
    (k : ℕ → ℕ) (R : Type) [Field R] : R := by
  letI : Fact (Irreducible t.f) := ⟨irr⟩
  letI := residueFintype t.f t.hm
  exact MvPolynomial.eval
    (fun a : AdjoinRoot t.f × AdjoinRoot t.f =>
      if t.M (finProdFinEquiv ((index t.f t.hm).symm a.1, (index t.f t.hm).symm a.2))
      then (1 : R) else 0)
    (nisanWigderson (AdjoinRoot t.f) R (k (Q t.f)))

/-- The nonzero language requires a valid encoding in the specified field scope.
Its complement uses the extension by zero on other strings. -/
def nonzeroNW (R : Type) [Field R] (u : FieldScope) (k : ℕ → ℕ) (x : List Bool) : Prop :=
  ∃ (t : MatrixData) (irr : Irreducible t.f), t.raw.serialize = x ∧
    u.includes false t.raw ∧ t.evalNW irr k R ≠ 0

theorem nonzeroNW_iff (R : Type) [Field R] (u : FieldScope) (k : ℕ → ℕ) (x : List Bool) :
    nonzeroNW R u k x ↔ (matrixCount u false k x : R) ≠ 0 := by
  constructor
  · rintro ⟨t,irr,rfl,good,h⟩
    letI : Fact (Irreducible t.f) := ⟨irr⟩
    exact (t.nw_eval good k R) ▸ (show t.evalNW irr k R ≠ 0 from h)
  · intro nonzero
    by_cases valid : ∃ r : RawMatrix, r.serialize = x ∧ u.includes false r ∧ r.valid
    · obtain ⟨r,rfl,good,t,rfl,irr⟩ := valid
      letI : Fact (Irreducible t.f) := ⟨irr⟩
      refine ⟨t,irr,rfl,good,?_⟩
      exact ne_of_eq_of_ne (t.nw_eval good k R) nonzero
    · rw [(malformed_matrix k valid).2, Nat.cast_zero] at nonzero
      exact (nonzero rfl).elim

theorem zeroNW_complete (R : Type) [Field R] [CharZero R]
    (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime)
    {k : ℕ → ℕ} (cap : WordTime marks (fun q => marks (k q)))
    (range : ∀ q, 1 < q → k q < q) (B : ℕ)
    (hk : ∀ q ≥ B, johnson q ≤ k q ∧ k q ≤ q / 3) :
    CoNPComplete (fun x => ¬nonzeroNW R u k x) := by
  simpa only [nonzeroNW_iff, ne_eq, not_not] using
    matrix_zero_coNP_complete R u hu cap range B hk

theorem nonzeroNW_complete (R : Type) [Field R] (ℓ : ℕ) [CharP R ℓ] (pos : 0 < ℓ)
    (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime)
    {k : ℕ → ℕ} (cap : WordTime marks (fun q => marks (k q)))
    (range : ∀ q, 1 < q → k q < q) (B : ℕ)
    (hk : ∀ q ≥ B, johnson q ≤ k q ∧ k q ≤ q / 3) :
    ModPComplete ℓ (nonzeroNW R u k) := by
  rw [show nonzeroNW R u k = fun x => (matrixCount u false k x : R) ≠ 0 from
    funext fun x => propext (nonzeroNW_iff R u k x)]
  exact matrix_nonzero_modP_complete R ℓ pos u hu cap range B hk

#print axioms MatrixData.evalNW
#print axioms nonzeroNW
#print axioms nonzeroNW_iff
#print axioms zeroNW_complete
#print axioms nonzeroNW_complete

end Andreev.Bit
