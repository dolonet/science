import KeepTests
import PaddedTests

namespace Andreev.Trace

open Polynomial Finset

/-- Retain enough trace tests and all reading rows, then pad to the target degree. -/
theorem keep_padding {K T : Type} [Field K] [Fintype K] [Fintype T]
    {p h k D : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card K = p ^ h)
    (C M : K[X]) (x : T → K) (hD : D ≤ k)
    (hroom : h * (D + 1) + Fintype.card T ≤ Fintype.card K - k)
    (hcap : k ≤ Fintype.card K) :
    ∃ (S : K → Set K) (scale : T → K)
      (e : {Z : K[X] // Z.natDegree ≤ D ∧ Pass p h C (M * Z)} ≃
        {P : K[X] // P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ S z}),
      ∀ Z t, (e Z).val.eval (x t) / scale t = Z.val.eval (x t) := by
  classical
  obtain ⟨U, hUcard, htest⟩ := keep_tests hq C M D
  let rows := U ∪ univ.image x
  have hrows (t : T) : x t ∈ rows :=
    mem_union_right _ (mem_image_of_mem x (mem_univ t))
  have hUrows : U ⊆ rows := subset_union_left _ _
  have hrowscard : rows.card ≤ Fintype.card K - k := by
    calc
      rows.card ≤ U.card + (univ.image x).card := card_union_le _ _
      _ ≤ h * (D + 1) + Fintype.card T :=
        Nat.add_le_add hUcard (card_image_le.trans_eq card_univ)
      _ ≤ Fintype.card K - k := hroom
  have hpad : k - D ≤ Fintype.card K - rows.card := by omega
  let allowed (y : K) : Set K :=
    {z | C.eval y ≠ 0 → tr p h (M.eval y * z / C.eval y ^ p) = 0}
  obtain ⟨roots, hdisjoint, hroots, _⟩ := exists_padding rows allowed hD hpad
  have hk : k = roots.card + D := by rw [hroots, Nat.sub_add_cancel hD]
  subst k
  let restrict := Equiv.subtypeEquivRight (fun Z : K[X] => show
      Z.natDegree ≤ D ∧ Pass p h C (M * Z) ↔ Old rows allowed D Z from by
    constructor
    · rintro ⟨hd, hp⟩
      exact ⟨hd, fun y _ hy => by simpa only [eval_mul] using hp y hy⟩
    · rintro ⟨hd, hp⟩
      exact ⟨hd, (htest Z hd).mpr (fun y hy => hp y (hUrows hy))⟩)
  let scale (t : T) := (rootProduct roots).eval (x t)
  refine ⟨paddedRow rows roots allowed, scale,
    restrict.trans (paddingEquiv rows roots hdisjoint allowed D), ?_⟩
  intro Z t
  have hn : scale t ≠ 0 := fun hz =>
    disjoint_left.mp hdisjoint (hrows t) ((eval_rootProduct_eq_zero_iff roots (x t)).mp hz)
  change (rootProduct roots * Z.val).eval (x t) / scale t = Z.val.eval (x t)
  rw [eval_mul, mul_div_cancel_left₀ _ hn]

#print axioms keep_padding

end Andreev.Trace
