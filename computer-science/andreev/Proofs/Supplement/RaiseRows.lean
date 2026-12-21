import Andreev.Padding

namespace Andreev.Raise

open Polynomial Finset

/-- The gap bound leaves enough roots outside the embedded field. -/
theorem choose_roots {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K] [DecidableEq K]
    (e : F →+* K) {k D : ℕ} (hk : k < Fintype.card F) (le : k ≤ D)
    (room : Fintype.card F - k ≤ Fintype.card K - D) :
    ∃ Z : Finset K, Disjoint (univ.map (⟨e, e.injective⟩ : F ↪ K)) Z ∧ Z.card + k = D ∧
      ∀ x : F, (rootProduct Z).eval (e x) ≠ 0 := by
  let emb : F ↪ K := ⟨e, e.injective⟩
  let U := univ.map emb
  have hcard : U.card = Fintype.card F := by simp [U]
  have hroom : D - k ≤ Fintype.card K - U.card := by
    rw [hcard]
    omega
  obtain ⟨Z, hdisjoint, hsize, _⟩ := exists_padding U (fun _ => Set.univ) le hroom
  refine ⟨Z, hdisjoint, ?_, ?_⟩
  · rw [hsize, Nat.sub_add_cancel le]
  · intro x hz
    have hx : e x ∈ U := mem_map.mpr ⟨x, mem_univ x, rfl⟩
    exact (disjoint_left.mp hdisjoint hx) ((eval_rootProduct_eq_zero_iff Z (e x)).mp hz)

end Andreev.Raise

#print axioms Andreev.Raise.choose_roots
