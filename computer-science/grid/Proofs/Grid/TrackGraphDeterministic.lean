import Grid.TrackGraphMachine

/-! With one source choice every scanned pair has at most one instruction
in the finite physical machine. An empty table entry is a halt. -/
namespace Grid.TrackGraph

variable {r q : ℕ}

theorem action_unique (P : Program r q 1) (p : Control r q) (x : LogGraph.InputSymbol)
    (a : Letter r) {c d : Option (Fin 1)} {u v : Action r q}
    (hu : micro P p x a c = some u) (hv : micro P p x a d = some v) : u = v := by
  cases c with
  | none =>
    cases d with
    | none => exact Option.some.inj (hu.symm.trans hv)
    | some k => cases p <;> simp [micro,fixed] at hu hv
  | some k =>
    cases d with
    | none => cases p <;> simp [micro,fixed] at hu hv
    | some l =>
      rw [Subsingleton.elim l k] at hv
      exact Option.some.inj (hu.symm.trans hv)

def Deterministic {q a : ℕ} (M : LogGraph.Machine q a) : Prop :=
  ∀ s x c u v, u ∈ M.transition s x c → v ∈ M.transition s x c → u = v

theorem machine_deterministic (P : Program r q 1) (K : ℕ) : Deterministic (machine P K) := by
  intro p x a u v hu hv
  obtain ⟨c,i,hi,rfl⟩ := (table_exact ..).mp hu
  obtain ⟨d,j,hj,rfl⟩ := (table_exact ..).mp hv
  exact congrArg Action.instruction (action_unique P _ _ _ hi hj)

end Grid.TrackGraph
