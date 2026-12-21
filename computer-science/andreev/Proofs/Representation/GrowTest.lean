import Regions

namespace Andreev.Routing

open Andreev.Network

variable {V E D A X : Type}

def CanGrow (H : Graph V E D) (s t : A → X)
    (U : V → Finset A) (M : E → Finset A) (p : E × A) : Prop :=
  p.2 ∈ M p.1 ∧ p.2 ∉ U (H.src p.1) ∧
  (AtVertex s t (U (H.src p.1)) (s p.2) ∨ AtVertex s t (U (H.src p.1)) (t p.2)) ∧
  ¬ AtVertex s t (U (H.dst p.1)) (s p.2) ∧ ¬ AtVertex s t (U (H.dst p.1)) (t p.2)

def addEdge [DecidableEq V] [DecidableEq A] (H : Graph V E D)
    (U : V → Finset A) (p : E × A) (v : V) : Finset A :=
  if v = H.src p.1 then insert p.2 (U v) else U v

#print axioms CanGrow
#print axioms addEdge

end Andreev.Routing
