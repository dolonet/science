import RaiseFit
import RaiseRows

namespace Andreev.Raise

open Polynomial Andreev.Projection

variable {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K] [DecidableEq K]
  (e : F →+* K)

theorem raise_polys {k D : ℕ} (hk : k < Fintype.card F) (le : k ≤ D)
    (room : Fintype.card F - k ≤ Fintype.card K - D) (S : F → Set F) :
    ∃ (Z : Finset K) (b : Fits F k S ≃ Fits K D (paddedRow (kept e) Z (source e S))),
      (∀ x : F, (rootProduct Z).eval (e x) ≠ 0) ∧
      (∀ P, (b P).val.val = rootProduct Z * P.val.val.map e) ∧
      (∀ P x, (b P).val.val.eval (e x) = (rootProduct Z).eval (e x) * e (P.val.val.eval x)) := by
  obtain ⟨Z,disjoint,eq,nz⟩ := choose_roots e hk le room
  subst D
  obtain ⟨b,hb⟩ := extend_fit e hk S
  let convert := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun P : K[X] => P.natDegree ≤ Z.card + k)
    (fun P => ∀ x, P.eval x ∈ paddedRow (kept e) Z (source e S) x)
  let corr := b.trans ((paddingEquiv (kept e) Z disjoint (source e S) k).trans convert.symm)
  have he (P : Fits F k S) : (corr P).val.val = rootProduct Z * P.val.val.map e := by
    change rootProduct Z * (b P).val = _
    rw [hb]
  refine ⟨Z,corr,nz,he,?_⟩
  intro P x
  rw [he,eval_mul,eval_map,eval₂_at_apply]

#print axioms raise_polys

end Andreev.Raise
