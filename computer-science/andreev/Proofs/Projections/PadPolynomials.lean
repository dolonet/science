import Andreev.Padding
import TapeBelow

namespace Andreev.Two

open Andreev.Projection DG29.TraceControls

/-- Padding transports row constraints from a strict degree bound to an inclusive cap. -/
theorem pad_below {K : Type} [Field K] [DecidableEq K]
    (T Z : Finset K) (S : K → Set K) (h : Disjoint T Z) {n k : ℕ}
    (hn : 0 < n) (eq : Z.card + n = k + 1) :
    ∃ e : {U : Poly K n // ∀ r ∈ T, U.val.eval r ∈ S r} ≃
        {V : BoundedPolynomial K k // ∀ r, V.val.eval r ∈ Andreev.paddedRow T Z S r},
      (∀ U, (e U).val.val = Andreev.rootProduct Z * U.val.val) ∧
        (∀ U r, r ∈ T →
          (e U).val.val.eval r / (Andreev.rootProduct Z).eval r = U.val.val.eval r) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hk : k = Z.card + m := by omega
  subst k
  let below := (Andreev.Bit.belowEquiv K (m + 1) m rfl).subtypeEquiv
    (p := fun U => ∀ r ∈ T, U.val.eval r ∈ S r)
    (q := fun U => ∀ r ∈ T, U.val.eval r ∈ S r) (fun _ => Iff.rfl)
  let old := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun p : Polynomial K => p.natDegree ≤ m) (fun p => ∀ r ∈ T, p.eval r ∈ S r)
  let padded := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun p : Polynomial K => p.natDegree ≤ Z.card + m)
    (fun p => ∀ r, p.eval r ∈ Andreev.paddedRow T Z S r)
  let e := below.trans (old.trans ((Andreev.paddingEquiv T Z h S m).trans padded.symm))
  have he (U) : (e U).val.val = Andreev.rootProduct Z * U.val.val := rfl
  refine ⟨e, he, ?_⟩
  intro U r hr
  have hnz : (Andreev.rootProduct Z).eval r ≠ 0 := fun hz =>
    Finset.disjoint_left.mp h hr ((Andreev.eval_rootProduct_eq_zero_iff Z r).mp hz)
  rw [he U, Polynomial.eval_mul, mul_div_cancel_left₀ _ hnz]

#print axioms Andreev.Two.pad_below

end Andreev.Two
