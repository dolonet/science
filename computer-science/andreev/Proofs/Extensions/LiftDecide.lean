import LiftCases
import LiftTests
import LiftFixed
import LiftSmall
import MatrixRequest
import LiftOdd
import LiftRoom
import LiftTrace
import LiftMatrix

namespace Andreev.Bit

open DG285.Membership.FieldInput Andreev.Nonprime

variable {I : Type*} (i : I → FieldRequest) {t : I → ℝ}

theorem FieldRequest.tall
    (b : ∀ j, Budget (i j).p (i j).f.natDegree (i j).s (i j).k (t j))
    (large : ∀ j, Q (i j).f / 3 < (i j).k)
    (other : ∀ j, (i j).f.natDegree = 3 ∨ 5 ≤ (i j).f.natDegree) :
    ∃ w : ∀ j, (i j).Table, SingleTime (fun j => (i j).word) (fun j => (i j).number) w := by
  refine FieldRequest.split i (FieldRequest.tests i).2.2 ?_ ?_
  · obtain ⟨w, hw, _⟩ := FieldRequest.matrix (fun j : {j // (i j).f.natDegree * (i j).s ^ 2 ≤ (i j).p} => i j.val)
      (fun j => (b j.val).hh) (fun j => j.property)
      (fun j => Nat.le_succ_of_le ((b j.val).matrix_low (large j.val)))
      (fun j => (b j.val).matrix_gap (other j.val) j.property)
    exact ⟨w,hw⟩
  · exact FieldRequest.trace (fun j : {j // ¬(i j).f.natDegree * (i j).s ^ 2 ≤ (i j).p} => i j.val) (fun j => (b j.val).hh)
      (fun j => (b j.val).fixed (other j.val) (lt_of_not_ge j.property))

/-- The scale in the promises never needs to be computed by the machine. -/
theorem FieldRequest.nonprime
    (b : ∀ j, Budget (i j).p (i j).f.natDegree (i j).s (i j).k (t j)) :
    ∃ w : ∀ j, (i j).Table, SingleTime (fun j => (i j).word) (fun j => (i j).number) w := by
  obtain ⟨low, odd, _⟩ := FieldRequest.tests i
  refine FieldRequest.split i low ?_ ?_
  · exact FieldRequest.small_cap _ (fun j => (b j.val).room) (fun j => j.property)
  let J := {j // ¬(i j).k ≤ Q (i j).f / 3}
  let l : J → I := Subtype.val
  refine FieldRequest.split (fun j => i (l j)) (odd.reindex l) ?_ ?_
  · let O := {j : J // (i (l j)).f.natDegree = 2 ∨ (i (l j)).f.natDegree = 4}
    let u (j : O) := l j.val
    choose a ha he base lower gap using fun j : O => (b (u j)).odd j.property
    obtain ⟨w, hw, _⟩ := FieldRequest.odd (fun j => i (u j)) ha
      (fun j => congrArg (fun h => (i (u j)).p ^ h) (he j)) base lower gap
    exact ⟨w, hw⟩
  let R := {j : J // ¬((i (l j)).f.natDegree = 2 ∨ (i (l j)).f.natDegree = 4)}
  let r (j : R) := l j.val
  have other (j : R) : (i (r j)).f.natDegree = 3 ∨ 5 ≤ (i (r j)).f.natDegree := by
    have hh := (b (r j)).hh
    have no : ¬((i (r j)).f.natDegree = 2 ∨ (i (r j)).f.natDegree = 4) := j.property
    omega
  exact FieldRequest.tall (fun j => i (r j)) (fun j => b (r j))
    (fun j => lt_of_not_ge j.val.property) other

#print axioms FieldRequest.tall
#print axioms FieldRequest.nonprime

end Andreev.Bit
