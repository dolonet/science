import JumpCancel

namespace Andreev.Trace.Jump

open Polynomial Andreev.Bit

theorem raised_equiv {K : Type} [Field K] [Fintype K] {p h D : ℕ}
    [Fact p.Prime] [CharP K p] {M C : K[X]} {U : Finset K}
    (hq : Fintype.card K = p^h) (hC : C.Monic) (hm : M.natDegree < C.natDegree)
    (hD : D+1 = (p-1)*C.natDegree)
    (test : ∀ P : K[X], P.natDegree ≤ D →
      (Pass p h C (M * P) ↔ ∀ a ∈ U, P.eval a ∈ linearAllowed p h C M a)) :
    ∃ e : ({P : K[X] // P.natDegree ≤ D ∧ Pass p h C (M * P)} × K) ≃
        {P : K[X] // P.natDegree ≤ D+1 ∧ ∀ x ∈ U, P.eval x ∈ linearAllowed p h C M x},
      (∀ P a, (e (P,a)).val = P.val + extra p M C a) ∧
      ∀ P a, (e (P,a)).val.coeff (D+1) = -a := by
  let Lower := {P : K[X] // P.natDegree ≤ D ∧ Pass p h C (M * P)}
  let Raised := {P : K[X] // P.natDegree ≤ D+1 ∧
    ∀ x ∈ U, P.eval x ∈ linearAllowed p h C M x}
  let toRaised (z : Lower × K) : Raised :=
    ⟨z.1.val + extra p M C z.2,
      (natDegree_add_le _ _).trans (max_le
        (z.1.property.1.trans (Nat.le_succ D)) (hD.symm ▸ extra_degree hm.le z.2)),
      add_preserves_retained hq z.1.property.2 z.2⟩
  let toLower (P : Raised) : Lower × K :=
    let a := -P.val.coeff (D+1)
    (⟨P.val - extra p M C a,
      cancel_real hq hC hm hD P.property.1 P.property.2
        (fun Q hd => (test Q hd).mpr)⟩, a)
  have top (P : Lower) (a : K) : (toRaised (P,a)).val.coeff (D+1) = -a := by
    change (P.val + extra p M C a).coeff (D+1) = -a
    have hc := extra_coeff (Fact.out : p.Prime).one_lt hC hm a
    rw [← hD] at hc
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le P.property.1), hc,
      zero_add]
  let e : (Lower × K) ≃ Raised :=
    { toFun := toRaised
      invFun := toLower
      left_inv := by
        rintro ⟨P, a⟩
        have ha : -(toRaised (P,a)).val.coeff (D+1) = a := by rw [top, neg_neg]
        apply Prod.ext
        · apply Subtype.ext
          change (P.val + extra p M C a) -
            extra p M C (-(toRaised (P,a)).val.coeff (D+1)) = P.val
          rw [ha, add_sub_cancel_right]
        · exact ha
      right_inv := by
        intro P
        apply Subtype.ext
        change (P.val - extra p M C (-(P.val.coeff (D+1)))) +
          extra p M C (-(P.val.coeff (D+1))) = P.val
        exact sub_add_cancel _ _ }
  exact ⟨e, fun _ _ => rfl, top⟩

end Andreev.Trace.Jump

#print axioms Andreev.Trace.Jump.raised_equiv
