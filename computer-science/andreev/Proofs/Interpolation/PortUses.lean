import RouteLayer
import MatchColors

namespace Andreev.Bit

/-- A producer may supply arbitrarily many ports. No argument port
is itself a producer. -/
structure PortUses (n : ℕ) where
  needs : Fin n → Fin n → Prop
  forward : ∀ i j, needs i j → i < j
  incoming : ∀ i j k, needs i k → needs j k → i = j
  separate : ∀ i j k, needs i j → ¬ needs j k

variable {n : ℕ}

def PortUses.next (p : PortUses n) (i j : Fin n) : Prop :=
  ∃ v, p.needs v j ∧ (i = v ∨ p.needs v i) ∧ i < j ∧
    ∀ r, p.needs v r → i < r → ¬ r < j

structure UsesTime {I : Type*} {A : Type} (x : I → List A) {m : I → ℕ}
    (p : ∀ i, PortUses (m i)) : Prop where
  size : SizeTime x (fun i => Numbering.fin (m i))
  edges : TestTime x (fun i => edgeOrder (m i)) (fun i a => (p i).needs a.1 a.2)

#print axioms PortUses.next
#print axioms UsesTime

end Andreev.Bit
