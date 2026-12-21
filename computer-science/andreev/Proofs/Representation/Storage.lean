import CompleteTest
import PowerDescent

namespace Andreev.Trace

open Polynomial Finset

variable {K I : Type} [Field K] [Fintype I]

/-- M is the product of the pairwise distinct monic cubics. B i is the
numerator of the i-th fraction after clearing all denominators. -/
structure Storage (Q B : I → K[X]) (M C : K[X]) (m : ℕ) : Prop where
  monic : ∀ i, (Q i).Monic
  irred : ∀ i, Irreducible (Q i)
  distinct : Function.Injective Q
  product : M = ∏ i, Q i
  mdeg : M.natDegree = 3 * Fintype.card I
  mne : M ≠ 0
  cdeg : C.natDegree = 3 * Fintype.card I + m
  residue : ∀ i, Q i ∣ C - B i
  unit : ∀ i, ¬ Q i ∣ C
  lower : ∀ i, (B i).natDegree < M.natDegree
  other : ∀ i j, i ≠ j → Q i ∣ B j

noncomputable def store {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (B : I → K[X]) (a : I → ZMod p) : K[X] :=
  ∑ i, Polynomial.C (algebraMap (ZMod p) K (a i)) * B i

end Andreev.Trace
