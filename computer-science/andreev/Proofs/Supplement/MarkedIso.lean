import MarkedCycle

namespace Andreev.Marked

abbrev Nodes (r : ℕ) := Fin (2*r)
abbrev Bonds (r : ℕ) := Fin (2*r) ⊕ Fin r

variable {r : ℕ} (hr : 0 < r) (σ τ : Equiv.Perm (Fin r))

/-- Keep edge identities, even when two bonds have the same endpoints. -/
structure Renaming where
  node : Equiv.Perm (Nodes r)
  bond : Equiv.Perm (Bonds r)
  ends : ∀ e,
    (node ((cycleGraph hr σ).src e) = (cycleGraph hr τ).src (bond e) ∧
     node ((cycleGraph hr σ).dst e) = (cycleGraph hr τ).dst (bond e)) ∨
    (node ((cycleGraph hr σ).src e) = (cycleGraph hr τ).dst (bond e) ∧
     node ((cycleGraph hr σ).dst e) = (cycleGraph hr τ).src (bond e))

#print axioms Renaming

end Andreev.Marked
