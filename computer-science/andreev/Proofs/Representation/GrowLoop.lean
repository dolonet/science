import GrowTest
import Expand
import SearchNumber

namespace Andreev.Bit

open Andreev.Network Andreev.Routing

variable {V E D A X : Type} [DecidableEq V] [DecidableEq A]

noncomputable def growStep (ord : Numbering (E × A)) (H : Graph V E D) (s t : A → X)
    (M : E → Finset A) (U : V → Finset A) : V → Finset A := by
  classical
  exact if h : ∃ p, CanGrow H s t U M p then addEdge H U (ord.first _ h) else U

noncomputable def growState (ord : Numbering (E × A)) (H : Graph V E D) (s t : A → X)
    (M : E → Finset A) (R : V → Finset A) : ℕ → V → Finset A
  | 0 => R
  | j+1 => growStep ord H s t M (growState ord H s t M R j)

#print axioms growStep
#print axioms growState

end Andreev.Bit
