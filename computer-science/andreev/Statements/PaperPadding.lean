import Andreev.Padding

namespace Andreev.Paper

open Polynomial

/-- Lemma 6, with the room condition written without truncated
subtraction. The same padding rows work for all lists. The equivalence
preserves membership in every label class on every retained row. -/
theorem lemma6 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (U : Finset K) {d k : ℕ} (hk : d ≤ k) (room : U.card + k ≤ Fintype.card K + d) :
    ∃ Z : Finset K, Disjoint U Z ∧ Z.card = k - d ∧
      (∀ x ∈ U, (rootProduct Z).eval x ≠ 0) ∧
      ∀ S : K → Set K, ∃ e : {P : K[X] // Old U S d P} ≃ {H : K[X] // Padded U Z S k H},
        (∀ P, (e P).val = rootProduct Z * P.val) ∧
        ∀ (H : {H : K[X] // Padded U Z S k H}) x, x ∈ U → ∀ A : Set K,
          H.val.eval x ∈ (fun y => (rootProduct Z).eval x * y) '' A ↔
            (e.symm H).val.eval x ∈ A := by
  obtain ⟨Z,hZ,hc,_⟩ := exists_padding U (fun _ => Set.univ) hk (by omega)
  have nz (x) (hx : x ∈ U) : (rootProduct Z).eval x ≠ 0 :=
    fun h => Finset.disjoint_left.mp hZ hx ((eval_rootProduct_eq_zero_iff Z x).mp h)
  refine ⟨Z,hZ,hc,nz,?_⟩
  have cap : Z.card + d = k := by omega
  rw [← cap]
  intro S
  let e := paddingEquiv U Z hZ S d
  refine ⟨e,fun _ => rfl,?_⟩
  intro H x hx A
  have eq : H.val = rootProduct Z * (e.symm H).val :=
    congrArg Subtype.val (e.apply_symm_apply H).symm
  rw [eq, eval_mul]
  constructor
  · rintro ⟨y,hy,he⟩
    exact (mul_left_cancel₀ (nz x hx) he) ▸ hy
  · intro h
    exact ⟨_,h,rfl⟩

#print axioms lemma6

end Andreev.Paper
