import OrbitPool

namespace Andreev.Two

open Finset

theorem rational_rows {F X : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype X]
    (x : X ↪ F) {l : ℕ} (size : 2 * Fintype.card X ≤ l)
    (room : 4 * l ≤ Fintype.card F) :
    ∃ (A : Finset F) (v : Fin (2 * Fintype.card X) ↪ F),
      A.card = l ∧ (∀ i, x i ∈ A) ∧ (∀ i, v i ∉ A) := by
  let S := (univ : Finset X).map x
  have hS : S.card = Fintype.card X := by simp [S]
  have hSle : S.card ≤ l := by omega
  have hfill : l - S.card + S.card = l := Nat.sub_add_cancel hSle
  have hfit : l - S.card + S.card ≤ (univ : Finset F).card := by
    rw [hfill, card_univ]
    omega
  obtain ⟨A, hSA, _, hA⟩ :=
    exists_intermediate_set (l - S.card) hfit (subset_univ S)
  rw [hfill] at hA
  have hcomplement : Fintype.card (Fin (2 * Fintype.card X)) ≤ Aᶜ.card := by
    rw [Fintype.card_fin, card_compl, hA]
    omega
  obtain ⟨v, hv⟩ := Function.Embedding.exists_of_card_le_finset hcomplement
  refine ⟨A, v, hA, fun i => hSA (mem_map.mpr ⟨i, mem_univ i, rfl⟩), ?_⟩
  intro i
  exact mem_compl.mp (hv ⟨i, rfl⟩)

theorem avoid_images {F X J : Type} [Field F] [Fintype F] [Fintype X] [Fintype J]
    (x : X → Option F) (r : J → Option F → Option F)
    (room : (Fintype.card J + 1) * Fintype.card X ≤ Fintype.card F) :
    ∃ o : Option F, (∀ i, x i ≠ o) ∧ (∀ j i, r j (x i) ≠ o) := by
  classical
  let f : Option J × X → Option F := fun p =>
    p.1.elim (x p.2) (fun j => r j (x p.2))
  have hsmall : Fintype.card (Option J × X) < Fintype.card (Option F) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_option]
    exact Nat.lt_succ_of_le room
  have hf : ¬ Function.Surjective f :=
    fun h => (Nat.not_le_of_lt hsmall) (Fintype.card_le_of_surjective f h)
  rw [Function.Surjective] at hf
  push_neg at hf
  obtain ⟨o, ho⟩ := hf
  exact ⟨o, fun i => ho (none, i), fun j i => ho (some j, i)⟩

#print axioms rational_rows
#print axioms avoid_images

end Andreev.Two
