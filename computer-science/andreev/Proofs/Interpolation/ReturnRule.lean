import RootRules
import CollapsePort

namespace Andreev.Bit

/-- A fixed root return is constant or reads one strictly earlier root source. -/
theorem exists_returnRule {s d : ℕ} (u : RootProgram s) (j : Fin (portWidth d)) :
    ∃ r : RootRule s d (2 * j.val),
      ∀ (x : Fin s → Bool) (z : RootVertex s d → Bool),
        r.run x z = u.graph.route d 0 (rootS z) j := by
  rcases u.graph.collapse d 0 j with ⟨c, hc⟩ | ⟨i, hi, c, hc⟩
  · refine ⟨{ wire := fun _ => .inr (.inl ())
              table := fun _ => c
              earlier := ?_ }, ?_⟩
    · intro a w h
      cases h
    · intro _ z
      exact (hc (rootS z)).symm
  · refine ⟨{ wire := fun _ => .inr (.inr (.inr (.inl i)))
              table := fun bits => xor (bits false) c
              earlier := ?_ }, ?_⟩
    · intro a w h
      cases h
      change 2 * i.val + 1 < 2 * j.val
      change i.val < j.val at hi
      omega
    · intro _ z
      exact (hc (rootS z)).symm

#print axioms exists_returnRule

end Andreev.Bit
