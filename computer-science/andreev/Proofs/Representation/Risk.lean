import Sample
import CubicSeed

namespace Andreev.Routing

open Finset
open scoped Classical

variable {K X : Type} [Fintype K] [DecidableEq X]

noncomputable def forbidden (r : K × K → Finset X) (F : Finset X) :=
  univ.filter (fun p => ¬ Disjoint (r p) F)

noncomputable def contacts (r : K × K → Finset X) (touch : X → Finset X) :=
  univ.filter (fun p : (K × K) × (K × K) => ¬ Disjoint (r p.2) ((r p.1).biUnion touch))

def Separate {N : Type} (a b : N → K) (i j : N) : Prop :=
  a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j

end Andreev.Routing
