import LinearPadding

namespace Andreev.Trace.Jump

open Polynomial Finset Andreev.Bit

theorem common_rows {K T : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype T]
    {p h k D : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card K = p ^ h)
    (C M : K[X]) (x : T → K) (hD : D ≤ k)
    (room : h * (D + 1) + Fintype.card T + k ≤ Fintype.card K) :
    ∃ U Z : Finset K, (∀ t, x t ∈ U) ∧ Disjoint U Z ∧ k = Z.card + D ∧
      ∀ P : K[X], P.natDegree ≤ D →
        (Pass p h C (M * P) ↔ ∀ z ∈ U, P.eval z ∈ linearAllowed p h C M z) := by
  obtain ⟨V,hV,test⟩ := keep_tests hq C M D
  let U := V ∪ univ.image x
  have size : U.card ≤ h * (D + 1) + Fintype.card T :=
    (card_union_le _ _).trans (Nat.add_le_add hV (card_image_le.trans_eq card_univ))
  obtain ⟨Z,hZ,card,_⟩ :=
    exists_padding U (linearAllowed p h C M) hD (by omega)
  refine ⟨U,Z,fun t => mem_union_right _ (mem_image_of_mem x (mem_univ t)),hZ,
    by omega,fun P hp => ⟨?_,?_⟩⟩
  · intro pass z _ hz
    simpa only [eval_mul] using pass z hz
  · intro ok
    exact (test P hp).mpr fun z hz => ok z (mem_union_left _ hz)

#print axioms Andreev.Trace.Jump.common_rows

end Andreev.Trace.Jump
