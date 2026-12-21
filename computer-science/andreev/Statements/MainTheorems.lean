import PaperCircuits
import PaperComparisons
import PaperDecision
import PaperForests
import PaperGraphNumbered
import PaperInterpolation
import PaperLinear
import PaperPadding
import PaperPathsTheorems
import PaperPowers
import PaperProjectionModular
import PaperProjectionNonnegative
import PaperProjectionTours
import PaperProjectionWindows
import PaperRangeDeterministic
import PaperRangeGrid
import PaperRangeNonprime
import PaperRangePacket
import PaperRangePointwise
import PaperReduction
import PaperRepresentation
import PaperSigns
import PaperSitesResults
import PaperTrace
import PaperUniversalCircuit
import PaperUniversalPrescribed
import PaperUniversalSizes
import PaperUniversalTrace
import RealBound

namespace Andreev.Paper

open Andreev.Bit Andreev.Network DG285.Plane

/-- At the strict Johnson cutoff the construction of Theorem 1 yields
a deterministic reduction preserving the entire witness set up to
bijection. Its consequences include both parts of Corollary 1, for
ordinary tables and for nonzero solutions with zero in every list. -/
theorem endToEnd :
    (∀ q : ℕ, 2 ≤ q → IsGreatest
      {d : ℕ | (d : ℝ) < (1/2 : ℝ) * Real.sqrt (q / Real.logb 2 q)} (johnson q)) ∧
    ∃ w : Construction, (∀ i, Represents (w i)) ∧
      RepresentationOrder (fun i : BuildInput => i) w ∧
      ∀ u : FieldScope, (∀ p, u = .powers p → p.Prime) → ∀ nz : Bool,
        MatrixMeaning u nz johnson ∧ Compiled w u nz johnson ∧
        WitnessReduction (matrixWitness u nz johnson) ∧
        DecisionComplete (matrixExists u nz johnson) ∧
        CountingComplete (matrixCount u nz johnson) := by
  obtain ⟨w,exactly,time,build⟩ := theorem1.2
  refine ⟨fun _ hq => DG29.strict_johnson hq,w,exactly,time,?_⟩
  intro u hu nz
  have actual := compile build u hu nz johnson_time 2 johnson_range
  have reduce := actual.reduces
  obtain ⟨decide,count⟩ := matrix_membership u nz johnson_time (by
    intro q hq
    have := (johnson_range q hq).2
    omega)
  exact ⟨corollary1.1 u nz johnson,actual,reduce,reduce.decision decide,reduce.counting count⟩

#print axioms endToEnd

end Andreev.Paper

/- Additional checks for interfaces used in the statement guide. -/
#print axioms Andreev.Bit.PaperSites.ControlRequest.sizes
#print axioms Andreev.Bit.PaperSites.Request.activeLength
#print axioms Andreev.Bit.PaperSites.Request.geometry
#print axioms Andreev.Bit.PaperSites.Request.noSites
#print axioms Andreev.Bit.PaperSites.rowsEncode
#print axioms Andreev.Paper.TraceParameters.input
#print axioms Andreev.Paper.UniversalLower
#print axioms Andreev.Paper.prefixTable
#print axioms Andreev.Paper.switchHyperplanes

/- The 35 statements in manuscript order. -/
#check Andreev.Paper.theorem1
#check Andreev.Paper.corollary1
#check Andreev.Paper.corollary2
#check Andreev.Paper.lemma1
#check Andreev.Paper.lemma2
#check Andreev.Paper.lemma3
#check Andreev.Paper.lemma4
#check Andreev.Paper.lemma5
#check Andreev.Paper.lemma6
#check Andreev.Paper.lemma7
#check Andreev.Paper.lemma8
#check Andreev.Paper.lemma9
#check Andreev.Paper.lemma10
#check Andreev.Paper.lemma11
#check Andreev.Paper.lemma12
#check Andreev.Paper.theorem2
#check Andreev.Paper.theorem3
#check Andreev.Paper.theorem4
#check Andreev.Paper.lemma13
#check Andreev.Paper.lemma14
#check Andreev.Paper.lemma15
#check Andreev.Paper.lemma16
#check Andreev.Paper.theorem5
#check Andreev.Paper.proposition1
#check Andreev.Paper.corollary3
#check Andreev.Paper.proposition2
#check Andreev.Paper.proposition3
#check Andreev.Paper.proposition4
#check Andreev.Paper.theorem6
#check Andreev.Paper.theorem7
#check Andreev.Paper.lemma17
#check Andreev.Paper.corollary4
#check Andreev.Paper.lemma18
#check Andreev.Paper.corollary5
#check Andreev.Paper.theorem8
