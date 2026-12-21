import GeneratePlan

namespace Andreev.Bit

abbrev RootVertex (s d : ℕ) :=
  Fin (portWidth d) ⊕ Fin (portWidth d) ⊕ Fin (s+1)

def rootKey (s d : ℕ) : RootVertex s d → ℕ
  | .inl j => 2*j.val
  | .inr (.inl j) => 2*j.val+1
  | .inr (.inr a) => 2*portWidth d + a.val

variable {V A : Type} {n s d : ℕ}

/-- A Boolean table and its wires, all preceding the supplied bound. -/
structure BitRule (A : Type) (n : ℕ) (V : Type) (k : V → ℕ) (t : ℕ) where
  wire : A → PlanWire n V
  table : (A → Bool) → Bool
  earlier : ∀ a w, wire a = .inr (.inr w) → k w < t

def BitRule.run {k : V → ℕ} {t : ℕ} (r : BitRule A n V k t)
    (x : Fin n → Bool) (z : V → Bool) : Bool :=
  r.table (fun a => planValue x z (r.wire a))

abbrev RootRule (s d t : ℕ) := BitRule Bool s (RootVertex s d) (rootKey s d) t

def rootR (z : RootVertex s d → Bool) (j : Fin (portWidth d)) := z (.inl j)
def rootS (z : RootVertex s d → Bool) (j : Fin (portWidth d)) := z (.inr (.inl j))
def rootA (z : RootVertex s d → Bool) (a : Fin (s+1)) := z (.inr (.inr a))

#print axioms BitRule.run
#print axioms rootKey

end Andreev.Bit
