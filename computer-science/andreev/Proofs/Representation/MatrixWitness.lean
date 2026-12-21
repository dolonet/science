import MatrixScope
import WitnessPadding

namespace Andreev.Bit

open DG285.Membership.FieldInput Andreev.Projection

/-- Only binary instances that serialize a valid matrix can have witnesses.
In nonzero mode every row is required to contain zero. -/
def matrixWitness (u : FieldScope) (nz : Bool) (k : ℕ → ℕ) : BitRelation :=
  fun x w => ∃ r : RawMatrix, r.serialize = x ∧ u.includes nz r ∧ r.accept k nz w

variable {u : FieldScope} {nz : Bool} {k : ℕ → ℕ} {x w : List Bool}

theorem matrixWitness_iff :
    matrixWitness u nz k x w ↔
      (parseMatrix x).serialize = x ∧ u.includes nz (parseMatrix x) ∧
        (parseMatrix x).accept k nz w := by
  constructor
  · rintro ⟨r,rfl,good,h⟩
    obtain ⟨t,he,_⟩ := RawMatrix.accept_valid h
    rw [RawMatrix.parse_serialize (r.shaped_iff.mpr ⟨t,he⟩)]
    exact ⟨rfl,good,h⟩
  · exact fun h => ⟨_,h⟩

theorem matrixWitness_length (h : matrixWitness u nz k x w) (hk : ∀ q, 1 < q → k q < q) :
    w.length ≤ x.length := by
  obtain ⟨r,rfl,_,hw⟩ := h
  exact (RawMatrix.accept_length hw hk).trans r.cells_le

theorem MatrixData.witness_iff (t : MatrixData) (good : u.includes nz t.raw) :
    matrixWitness u nz k t.raw.serialize w ↔ t.raw.accept k nz w := by
  rw [matrixWitness_iff,RawMatrix.parse_serialize (t.raw.shaped_iff.mpr ⟨t,rfl⟩)]
  simp [good]

noncomputable def MatrixData.witnessEquiv (t : MatrixData) [Fact (Irreducible t.f)]
    (good : u.includes nz t.raw) (k : ℕ → ℕ) :
    {g : BoundedPolynomial (AdjoinRoot t.f) (k (Q t.f)) // Eligible (index t.f t.hm) t.M nz g} ≃
      {w // matrixWitness u nz k t.raw.serialize w} :=
  (t.certificateEquiv k nz).trans
    (Equiv.subtypeEquiv (Equiv.refl _) (fun _ => (t.witness_iff good).symm))

theorem matrixWitness_time (u : FieldScope) (nz : Bool)
    (cap : WordTime marks (fun q => marks (k q))) :
    VerifierTime (matrixWitness u nz k) := by
  let T := List Bool × List Bool
  let a (t : T) := t.1
  let b (t : T) := t.2
  have left := WordTime.fst a b
  have raw := left.parseMatrix
  have encoding := raw.serialize.listEq left
  have accept := raw.accept cap (WordTime.fixed _ [nz]) (WordTime.snd a b)
  refine (encoding.two ((raw.includes u nz).two accept (· && ·)) (· && ·)).congr (fun _ => rfl) ?_
  intro t
  apply congrArg (fun v => [v])
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,truthBit_iff,decide_eq_true_eq,matrixWitness_iff]

#print axioms matrixWitness
#print axioms matrixWitness_iff
#print axioms matrixWitness_length
#print axioms MatrixData.witnessEquiv
#print axioms matrixWitness_time

end Andreev.Bit
