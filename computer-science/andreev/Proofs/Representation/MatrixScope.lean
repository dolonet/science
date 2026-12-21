import MatrixBitsIO
import ZeroCells

namespace Andreev.Bit

inductive FieldScope
  | all
  | primes
  | powers (p : ℕ)

def FieldScope.allowed (u : FieldScope) (r : RawMatrix) : Prop :=
  match u with
  | .all => True
  | .primes => r.d = 1
  | .powers p => r.p = p

def FieldScope.includes (u : FieldScope) (nz : Bool) (r : RawMatrix) : Prop :=
  u.allowed r ∧ (nz = true → r.zeroCells)

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {r : I → RawMatrix}

theorem MatrixCost.allowed (h : MatrixCost x r) (u : FieldScope) :
    WordTime x (fun i => [truthBit (u.allowed (r i))]) := by
  cases u with
  | all =>
    refine (WordTime.fixed x [true]).congr (fun _ => rfl) ?_
    intro _
    simp [FieldScope.allowed]
  | primes =>
    refine (h.degree.equal (WordTime.fixed x (marks 1))).congr (fun _ => rfl) ?_
    intro i
    simp [FieldScope.allowed,truthBit]
  | powers p =>
    refine (h.base.equal (WordTime.fixed x (marks p))).congr (fun _ => rfl) ?_
    intro i
    simp [FieldScope.allowed,truthBit]

theorem MatrixCost.includes (h : MatrixCost x r) (u : FieldScope) (nz : Bool) :
    WordTime x (fun i => [truthBit (u.includes nz (r i))]) := by
  refine ((h.allowed u).two h.zeroCells (fun b z => b && (!nz || z))).congr (fun _ => rfl) ?_
  intro i
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  cases nz <;> simp [FieldScope.includes]

#print axioms FieldScope.allowed
#print axioms FieldScope.includes
#print axioms MatrixCost.allowed
#print axioms MatrixCost.includes

end Andreev.Bit
