import LabelTime
import OrbitTime
import SampleTime

namespace Andreev.Bit

open Andreev.Routing

variable {N K : Type} [Field K] [DecidableEq K]

def safePaths (a b : N → K) (c : K) (P : N → Finset (Option K)) : Prop :=
  (∀ i, ∀ x ∈ P i, Good c x) ∧
  ∀ i j, Separate a b i j → Disjoint (P j) ((P i).biUnion (touch c))

#print axioms safePaths

end Andreev.Bit
