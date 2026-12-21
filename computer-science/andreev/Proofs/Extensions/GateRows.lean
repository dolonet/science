import MatrixGate

namespace Andreev.MatrixGate

open DG285.Grid

variable {F : Type} [Field F] {n s : ℕ}

theorem mark_inj (F : Type) [Field F] (c : Circuit n s) (i : Fin n) :
    Function.Injective (mark F c i) := by
  intro b b' h
  have hd := congrArg Prod.fst h
  cases b <;> cases b' <;> simp [mark] at hd ⊢

theorem input_rule (c : Circuit n s) (u : F) (i : Fin n) (d y : F) :
    rule c u (c.input i) d y ↔ ∃ b, (d, y) = mark F c i b := by
  constructor
  · rintro (⟨t, hlegal, rfl, rfl, hout⟩ | ⟨_, hout, rfl, rfl⟩)
    · rw [c.input_node, Legal] at hlegal
      refine ⟨t.result, ?_⟩
      have h : ¬ (c.input i = c.output ∧ t.result = false) := by
        rintro ⟨he, hb⟩
        simp [hb] at hout
        exact hout he
      simp [mark, h, pack, hlegal.1, hlegal.2]
    · exact ⟨false, by simp [mark, hout]⟩
  · rintro ⟨b, hb⟩
    have hd := congrArg Prod.fst hb
    have hy := congrArg Prod.snd hb
    by_cases h : c.input i = c.output ∧ b = false
    · rcases h with ⟨hout, rfl⟩
      exact Or.inr ⟨⟨i, rfl⟩, hout, by simpa [mark] using hd, by simpa [mark, hout] using hy⟩
    · refine Or.inl ⟨⟨false, false, b⟩, ?_, ?_, ?_, ?_⟩
      · simp [c.input_node, Legal]
      · exact hd
      · simpa [mark, h, pack] using hy
      · intro hout
        cases b <;> simp_all

theorem mark_right (c : Circuit n s) (i : Fin n) (x : Fin n → Bool)
    (hx : accepted c x) : mark F c i (x i) = (((x i).toNat : F), 0) := by
  have h : ¬ (c.input i = c.output ∧ x i = false) := by
    rintro ⟨hout, hb⟩
    rw [accepted, ← hout, eval.eq_1, c.input_node] at hx
    change x i = true at hx
    rw [hb] at hx
    contradiction
  simp [mark, h]

#print axioms Andreev.MatrixGate.mark_inj
#print axioms Andreev.MatrixGate.input_rule
#print axioms Andreev.MatrixGate.mark_right

end Andreev.MatrixGate
