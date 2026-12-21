import RulePlan

namespace Andreev.Bit

variable {s d : ℕ}

theorem RootProgram.accepts_iff (u : RootProgram s) (big : 2*s < 2^d)
    (x : Fin s → Bool) (S : Fin (portWidth d) → Bool)
    (sol : RootEq (u.read x) u.op u.graph S) :
    u.accepts big x ↔ S (rootOutput big) = true ∧
      ∀ a, u.pad a = true → u.read x a = false := by
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨T,eq,bit⟩
    rwa [(root_unique d (u.read x) u.op u.graph).unique sol eq]
  · exact fun bit => ⟨S,sol,bit⟩

theorem RootProgram.planned (u : RootProgram s) (big : 2*s < 2^d)
    (r : ∀ v, RootRule s d (rootKey s d v))
    (rs : ∀ j x z, (r (.inl j)).run x z = u.graph.route d 0 (rootS z) j)
    (ss : ∀ j x z, (r (.inr (.inl j))).run x z = rootSource (u.read x) u.op (rootR z) j)
    (pad : ∀ x z, (∀ a, rootA z a = (r (.inr (.inr a))).run x z) →
      (rootA z (Fin.last s) = true ↔ rootS z (rootOutput big) = true ∧
        ∀ a, u.pad a = true → u.read x a = false))
    (x : Fin s → Bool) :
    (makePlan (rootKey s d) r (.inr (.inr (Fin.last s)))).accepted x ↔ u.accepts big x := by
  let p := makePlan (rootKey s d) r (.inr (.inr (Fin.last s)))
  obtain ⟨z,h⟩ := p.valid_exists false x
  have eq := (makePlan_valid _ _ _ _ _).mp h
  have returns : rootR z = u.graph.route d 0 (rootS z) :=
    funext fun j => (eq (.inl j)).trans (rs j x z)
  have root : RootEq (u.read x) u.op u.graph (rootS z) := by
    intro j
    rw [← returns]
    exact (eq (.inr (.inl j))).trans (ss j x z)
  rw [u.accepts_iff big x _ root, ← pad x z (fun a => eq (.inr (.inr a)))]
  exact ⟨by
    rintro ⟨z',h',a⟩
    rw [p.valid_unique h' h] at a
    exact a, fun a => ⟨z,h,a⟩⟩

#print axioms RootProgram.accepts_iff
#print axioms RootProgram.planned

end Andreev.Bit
