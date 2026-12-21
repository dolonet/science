import MatrixGate

namespace Andreev.MatrixGate

theorem pack_inj {F : Type} [Field F] {u : F} (h : Good u) {l r i j : Bool}
    (eq : pack u l r = pack u i j) : l = i ∧ r = j := by
  obtain ⟨h0, h1, hm1⟩ := h
  cases l <;> cases r <;> cases i <;> cases j <;> simp [pack] at eq ⊢
  all_goals first
    | exact h0 eq
    | exact h0 eq.symm
    | exact h1 eq
    | exact h1 eq.symm
    | exact hm1 (by linear_combination eq)
    | exact hm1 (by linear_combination -eq)

theorem good_exists (F : Type) [Field F] [Fintype F] (size : 4 ≤ Fintype.card F) :
    ∃ u : F, Good u := by
  classical
  let excluded : Finset F := {0, 1, -1}
  have bound : excluded.card ≤ 3 := by
    calc
      excluded.card ≤ ({1, -1} : Finset F).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({-1} : Finset F).card + 1) + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  have outside : ¬ (Finset.univ : Finset F) ⊆ excluded := by
    intro subset
    have card_le : Fintype.card F ≤ excluded.card := by
      simpa using Finset.card_le_card subset
    omega
  obtain ⟨u, _, hu⟩ := Finset.not_subset.mp outside
  exact ⟨u, by simpa [excluded, Good, not_or] using hu⟩
end Andreev.MatrixGate

#print axioms Andreev.MatrixGate.pack_inj
#print axioms Andreev.MatrixGate.good_exists
