import MatrixValidation

namespace Andreev.Bit

open DG285.Membership.FieldInput Andreev.Projection

/-- The parameter function is applied to the order of the field. -/
def MatrixData.accept (t : MatrixData) [Fact (Irreducible t.f)] (k : ℕ → ℕ)
    (nz : Bool) (w : List Bool) : Prop :=
  AcceptTape (index t.f t.hm) (k (Q t.f)) t.M nz w

def RawMatrix.accept (r : RawMatrix) (k : ℕ → ℕ) (nz : Bool) (w : List Bool) : Prop :=
  ∃ (t : MatrixData) (hi : Fact (Irreducible t.f)), t.raw = r ∧ @MatrixData.accept t hi k nz w

theorem MatrixData.raw_accept (t : MatrixData) [hi : Fact (Irreducible t.f)] (k : ℕ → ℕ)
    (nz : Bool) (w : List Bool) : t.raw.accept k nz w ↔ t.accept k nz w := by
  constructor
  · rintro ⟨s,hs,h,hw⟩
    cases raw_injective h
    exact hw
  · exact fun h => ⟨t,hi,rfl,h⟩

noncomputable def MatrixData.certificateEquiv (t : MatrixData) [Fact (Irreducible t.f)]
    (k : ℕ → ℕ) (nz : Bool) :
    {g : BoundedPolynomial (AdjoinRoot t.f) (k (Q t.f)) // Eligible (index t.f t.hm) t.M nz g} ≃
      {w : List Bool // t.raw.accept k nz w} :=
  (tapeEquiv (index t.f t.hm) _ t.M nz).trans
    (Equiv.subtypeEquiv (Equiv.refl _) (fun w => (t.raw_accept k nz w).symm))

theorem RawMatrix.accept_valid {r : RawMatrix} {k : ℕ → ℕ} {nz : Bool} {w : List Bool}
    (h : r.accept k nz w) : r.valid := by
  obtain ⟨t,hi,he,_⟩ := h
  exact ⟨t,he,hi.out⟩

theorem RawMatrix.accept_length {r : RawMatrix} {k : ℕ → ℕ} {nz : Bool} {w : List Bool}
    (h : r.accept k nz w) (hk : ∀ q, 1 < q → k q < q) : w.length ≤ r.cells.length := by
  obtain ⟨t,hi,rfl,hw⟩ := h
  letI := hi
  have hd : t.f.natDegree ≠ 0 :=
    fun e => hi.out.not_unit ((t.hm.natDegree_eq_zero_iff_eq_one.mp e).symm ▸ isUnit_one)
  have hq : 1 < Q t.f := t.hp.out.one_lt.trans_le (Nat.le_self_pow hd _)
  rw [acceptTape_length _ hw]
  simp only [MatrixData.raw,List.length_ofFn]
  exact Nat.mul_le_mul_right _ (hk _ hq)

#print axioms RawMatrix.accept
#print axioms MatrixData.raw_accept
#print axioms MatrixData.certificateEquiv
#print axioms RawMatrix.accept_valid
#print axioms RawMatrix.accept_length

end Andreev.Bit
