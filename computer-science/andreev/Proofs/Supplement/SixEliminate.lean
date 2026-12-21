import SixSpan
import PackedEnd

namespace Andreev.SixCheck

/-- The diagonal test and the final rows determine all the query values. -/
theorem six_eliminate {n t d M R plan : ℕ} (size : 0 < n+t)
    (run : pivotRun (n+t) n d plan n 0 M = R)
    (diag : squareBlock (n+t) n R = packedIdentity (n+t) n)
    {response : Fin d → ℕ}
    (tail : ∀ j : Fin d, packedRow (n+t) (R >>> ((n+t)*n)) j.val = response j * 2^n)
    (initial : ∀ j : Fin d, packedRow (n+t) (M >>> ((n+t)*n)) j.val < 2^n) :
    Function.Bijective (fun x : Fin n → ZMod 2 => fun i : Fin n => E (t := t) M x i.val) ∧
    ∀ (j : Fin d) (x : Fin n → ZMod 2),
      (∀ i : Fin n, E (t := t) M x i.val = wt (packedRow (n+t) M (n+j.val)) i.val) →
        ∀ l : Fin t, E (t := t) M x (n+l.val) = wt (response j) l.val := by
  have inv : PackedRowInvariant (n+t) n d M R := by
    rw [← run]
    intro P init add
    exact pivot_invariant size plan n 0 M (by omega) init add
  have basis := fun i : Fin n => squareBlock_correct size (Nat.le_add_right n t) diag i.isLt
  exact ⟨packedBasis_bijective inv basis,
    packedResponse_eq inv basis (fun j => by rw [packed_tail]; exact tail j)
      (fun j => by rw [packed_tail]; exact initial j)⟩

#print axioms six_eliminate

end Andreev.SixCheck
