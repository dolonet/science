import Grid.PortPair

/-! Exact syntax for paired input. The reader used for the inverse
law stops after the fields. A format test must check the whole word. -/
namespace Grid.FiniteLower.Port

def readPair (x : Bits) : Option (Bits × Bits) := do
  let z ← recover x
  if paired z = x then some z else none

theorem readPair_exact (x : Bits) (z : Bits × Bits) : readPair x = some z ↔ x = paired z := by
  constructor
  · intro h
    obtain ⟨y,_,he⟩ := Option.bind_eq_some.mp h
    split at he
    · rename_i h
      rw [← Option.some.inj he,h]
    · contradiction
  · rintro rfl
    obtain ⟨a,b⟩ := z
    simp [readPair,pair_inverse]

theorem appended (z : Bits × Bits) (u : Bits) (h : u ≠ []) :
    readPair (paired z ++ u) ≠ some z := by
  rw [Ne,readPair_exact]
  intro he
  have hh := congrArg List.length he
  rw [List.length_append] at hh
  exact h (List.length_eq_zero.mp (by omega))

end Grid.FiniteLower.Port
