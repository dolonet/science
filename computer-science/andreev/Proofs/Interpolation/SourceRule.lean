import RootRules

namespace Andreev.Bit

theorem exists_sourceRule {s d : ℕ} (u : RootProgram s) (j : Fin (portWidth d)) :
    ∃ r : RootRule s d (2 * j.val + 1), ∀ (x : Fin s → Bool) (z : RootVertex s d → Bool),
      r.run x z = rootSource (u.read x) u.op (rootR z) j := by
  let zero : RootRule s d (2 * j.val + 1) :=
    { wire := fun _ => .inr (.inl ())
      table := fun _ => false
      earlier := by intro a w eq; cases eq }
  by_cases data : j.val / 4 < s
  · by_cases first : j.val % 4 = 0
    · let i : Fin s := ⟨j.val / 4, data⟩
      refine ⟨
        { wire := fun _ => .inl i
          table := fun b => xor (b false) (u.flip i)
          earlier := by intro a w eq; cases eq }, ?_⟩
      intro x z
      simp only [rootSource, dif_pos data, if_pos first]
      rfl
    · refine ⟨zero, ?_⟩
      intro x z
      simp only [rootSource, dif_pos data, if_neg first]
      rfl
  · by_cases argument : j.val % 4 < 2
    · refine ⟨
        { wire := fun _ => .inr (.inr (.inl j))
          table := fun b => b false
          earlier := by
            intro a w eq
            cases eq
            change 2 * j.val < 2 * j.val + 1
            omega }, ?_⟩
      intro x z
      simp only [rootSource, dif_neg data, if_pos argument]
      rfl
    · by_cases output : j.val % 4 = 2
      · let left : Fin (portWidth d) := ⟨4 * (j.val / 4), by omega⟩
        let right : Fin (portWidth d) := ⟨4 * (j.val / 4) + 1, by omega⟩
        refine ⟨
          { wire := fun a => .inr (.inr (.inl (if a then right else left)))
            table := fun b => u.op (j.val / 4) (b false) (b true)
            earlier := by
              intro a w eq
              cases eq
              cases a
              · change 2 * (4 * (j.val / 4)) < 2 * j.val + 1
                omega
              · change 2 * (4 * (j.val / 4) + 1) < 2 * j.val + 1
                omega }, ?_⟩
        intro x z
        simp only [rootSource, dif_neg data, if_neg argument, dif_pos output]
        rfl
      · refine ⟨zero, ?_⟩
        intro x z
        simp only [rootSource, dif_neg data, if_neg argument, dif_neg output]
        rfl

#print axioms exists_sourceRule

end Andreev.Bit
