# Statement index

[Binary Template Searches on Finite Grids](paper/main.tex) · [761 selected declarations](Statements/MainTheorems.lean) · [Build and verification](README.md)

A black support is a finite set of cells. [Search](Proofs/Grid/Basic.lean#L18) asks whether some allowed shift matches it. [Valid](Proofs/Grid/Basic.lean#L20) records the assumptions on the window, the prescribed black and white cells and the shifts. The [truth table](Proofs/Grid/Recovery.lean#L10) is the family of accepted supports, so counting distinct tables counts distinct functions.

The numbers below refer to the article. Follow the links to the corresponding Lean declarations. See the [scope of the formal proofs](README.md#scope) before citing a formal result.

## Sections 2–4. Recovery and representation

| Result | Where to read the proof |
| --- | --- |
| Theorem 1 | The [minimum and maximum weights](Proofs/Grid/Recovery.lean#L36) identify two layers. The [black sets](Proofs/Grid/Recovery.lean#L49) of the lightest accepted images and the [white sets](Proofs/Grid/Recovery.lean#L59) of the heaviest accepted images determine the [normalized template and shifts](Proofs/Grid/Recovery.lean#L133), even when [one colour is absent](Proofs/Grid/Recovery.lean#L80). |
| Lemma 2 | [Fixing the cells outside one placement](Proofs/Grid/IsolationVectors.lean#L28) leaves exactly [its own matching condition](Proofs/Grid/Isolation.lean#L122). |
| Corollary 3 | The [essential cells](Proofs/Grid/Isolation.lean#L172) are the union of the placed masks. The [placement DNF](Proofs/Grid/IsolationDNF.lean#L62) attains both [lower bounds](Proofs/Grid/IsolationDNF.lean#L197). Equality in the literal count [determines all terms](Proofs/Grid/IsolationDNF.lean#L207). |
| Theorem 4 | For a search, [representation by whole figures](Proofs/Grid/Dictionary.lean#L41) is equivalent to the [lower-layer criterion](Proofs/Grid/Dictionary.lean#L117). On a rectangle this gives a [bounding-box test](Proofs/Grid/Boxes.lean#L123). A [failure certificate](Proofs/Grid/Failure.lean#L16) consists of the empty support or two translates with different labels. |
| Proposition 5 | A [single whole figure](Proofs/Grid/Dictionary.lean#L161) defines a search exactly when it fits in one position. In a [minimum dictionary](Proofs/Grid/IsolationMinimum.lean#L28) there is [one representative per accepted translation class](Proofs/Grid/IsolationMinimum.lean#L23). |
| Lemma 6 | [Separation and uniqueness](Proofs/Grid/WhiteLemma.lean) for invariant white templates. `White.Stable` permits acceptance of the empty support. The predicate `Invariant` also requires rejection of that support. |
| Theorem 7 | [Full fibres and the projection formula](Proofs/Grid/RectWhiteFinal.lean) characterize all normalized white masks and start sets. The [converse](Proofs/Grid/WhiteProduct.lean) handles an arbitrary shift using residues. |
| Theorem 8 | On a window with at least two cells, the [least boundary loss](Proofs/Grid/SharpBoundary.lean#L13) determines a [strict upper bound on the probability of representation](Proofs/Grid/SharpBoundary.lean#L46) among searches accepting a [movable figure](Proofs/Grid/Movable.lean#L11). On a rectangle the loss equals the [cross-section size](Proofs/Grid/SharpBoundary.lean#L55) perpendicular to a longest axis. |

## Sections 5–6. Counting functions and taking limits

| Result | Where to read the proof |
| --- | --- |
| Section 5.1 | On an arbitrary finite window, sum over shapes to count [figures](Proofs/Grid/Black.lean#L135), [searches](Proofs/Grid/Shapes.lean#L187), [full searches](Proofs/Grid/Shapes.lean#L194) and [representable searches](Proofs/Grid/Black.lean#L107). |
| Theorem 9 | [Encoding and tail](Proofs/Grid/LossWindow.lean), [single-start failures](Proofs/Grid/LossWindowFailures.lean), [finite inequalities](Proofs/Grid/LossWindowBounds.lean) and [the overlap refinement](Proofs/Grid/OverlapFinal.lean). See also [convergence](Proofs/Grid/LossWindowLimits.lean), [relative error](Proofs/Grid/LossWindowRelative.lean) and the two examples on the line, [an interval with isolated points](Proofs/Grid/LossWindowLineLimit.lean) and [opposite powers of five](Proofs/Grid/SharpLimit.lean). |
| Section 5.1 | Count [invariant white searches](Proofs/Grid/LossWhiteCounts.lean) and bound their [deficit from the binary mass](Proofs/Grid/LossWhiteLimits.lean) for arbitrary lattice windows. |
| Theorem 10 | On rectangles, the five sums count [figures](Proofs/Grid/Enumeration.lean#L71), [patches](Proofs/Grid/Enumeration.lean#L112), [full searches](Proofs/Grid/Enumeration.lean#L76), [all searches](Proofs/Grid/Enumeration.lean#L81) and [representable searches](Proofs/Grid/Enumeration.lean#L97). The [dual sum](Proofs/Grid/Enumeration.lean#L89) groups searches by the shape of the shift set. |
| Section 5.2 | [White divisor sum](Proofs/Grid/RectWhitePacking.lean) over all subsets of axes, including the empty subset. |
| Section 5.2 | [Counts on a row](Proofs/Grid/IsolationRow.lean#L161). |
| Proposition 11 | [Second differences](Proofs/Grid/IsolationCountsBoxes.lean#L161) and the [scaled transform](Proofs/Grid/IsolationCountsInteger.lean#L44) give [all five counts](Proofs/Grid/IsolationCountsScreen.lean#L94). Separate bounds cover [arithmetic operations](Proofs/Grid/IsolationCountsCost.lean#L106), [storage](Proofs/Grid/IsolationCountsCost.lean#L130) and [bit lengths](Proofs/Grid/IsolationCountsWidth.lean#L84). |
| Theorem 12 | When the longest side has length at least two, the [normalized counts](Proofs/Grid/Uniform.lean#L9) satisfy [five uniform estimates](Proofs/Grid/Uniform.lean#L16). The [sharp inequalities](Proofs/Grid/SharpUniform.lean) give the constant 4 for both remainders, independently of dimension. The two nonnegative remainders [count specific subfamilies](Proofs/Grid/Residual.lean#L138) and vanish on a row. |
| Corollary 13 | The [first corrections with unit axes omitted](Proofs/Grid/UniformLimitsCorrections.lean) have explicit error bounds once the cross-section has at least as many cells as there are axes. |
| Corollary 14 | The [three leading masses](Proofs/Grid/UniformLimitsCombined.lean) allow varying dimension. Compare [dictionary](Proofs/Grid/UniformLimitsTall.lean) and [invariance](Proofs/Grid/UniformLimitsInvariant.lean) probabilities when the longest side is at least three. On [cubes](Proofs/Grid/UniformLimitsCubeProbabilities.lean) the additional white contribution dominates. [Finite bounds](Proofs/Grid/Corrections.lean#L46) give the three limits on [rectangles of fixed dimension](Proofs/Grid/EstimatesSampleLimits.lean#L31). Compare the [sharp estimate for squares](Proofs/Grid/EstimatesSampleLimits.lean#L59) with the [limits on binary cubes](Proofs/Grid/EstimatesSampleLimits.lean#L47). |

Corollary 14 compares the proportions of representable searches in three samples.

1. All searches.
2. Searches accepting a movable figure.
3. Searches allowing at least two shifts.

The last two samples differ but contain [the same representable searches](Proofs/Grid/EstimatesMultiple.lean#L107). When the cross-section grows in [fixed dimension](Proofs/Grid/Asymptotic.lean#L26), the three proportions tend to $(1,0,1)$. On binary cubes of growing dimension they tend to $(1,0,0)$.

## Section 7 and Appendix A. Recognition and minimization

**Proposition 15.** [The word-addressed statement](Proofs/Grid/TruthTable.lean) quantifies over any numbering of the cells, including lexicographic order. The [truth-table recognizer](Proofs/Grid/ComplexityComplete.lean#L48) recovers a normalized description whenever one exists. Each address occurs at most once in the charged schedule. The [operation bound](Proofs/Grid/ComplexityMetered.lean#L91) counts setup scans and traversal calls. The [storage bound](Proofs/Grid/ComplexitySpace.lean) counts the listed slots for packed words. The [optimal expected number of probes](Proofs/Grid/ComplexityGridProbes.lean#L76) is a separate decision-tree result.

**Theorem 16.** [ClassificationFinal](Proofs/Grid/ClassificationFinal.lean) proves `Grid.Classification.theorem16`. Expand [Statement](Proofs/Grid/ClassificationTheorem.lean) and [the completeness predicates](Proofs/Grid/ClassificationHard.lean). In all cases [Target](Proofs/Grid/RecognizeTargets.lean) ranges over three search classes, invariant functions and dictionaries. Read the [deterministic test](Proofs/Grid/PlainRun.lean) for the separate single-figure case. Membership is on arbitrary binary strings. Lower bounds require a valid row on positive and negative inputs. The two logspace compilers emit the row by local, finite-state operations.

**Theorem 16, component proofs.** For DNF input of width at most two, the [search test](Proofs/Grid/ComplexityTwoSAT.lean#L89) and [dictionary test](Proofs/Grid/ComplexityTwoSAT.lean#L152) use a [polynomial 2-SAT solver](Proofs/Grid/ComplexitySatBound.lean#L145). For unrestricted width, see the [single-figure test](Proofs/Grid/SuccinctCostRaw.lean#L50) and the certificates for failure of [search](Proofs/Grid/SuccinctCostRaw.lean#L69) and [dictionary](Proofs/Grid/SuccinctCostRaw.lean#L57) membership. The reduction from 3-CNF unsatisfiability produces a [DNF of width at most three](Proofs/Grid/ComplexityGridSAT.lean#L66). On a row, unsatisfiability is equivalent to membership in any one of the [three search families](Proofs/Grid/ComplexityGridSAT.lean#L90). The same holds for [whole-figure dictionaries](Proofs/Grid/ComplexityGridSAT.lean#L95).

The [common row test](Proofs/Grid/SignedGuard.lean) handles all five target classes, including invariance without a condition on the empty support. Its [actual output](Proofs/Grid/SignedOutput.lean) is a cleaned grid DNF. See [reachability](Proofs/Grid/SignedGraph.lean) for sign bounds (1,1), [monotone circuit value](Proofs/Grid/SignedCircuit.lean) for (2,1) and (1,2), and [3-CNF unsatisfiability](Proofs/Grid/SignedClauses.lean) for (2,2). [Record transducers](Proofs/Grid/SignedReductions.lean) have a fixed instruction table and a [bounded stack](Proofs/Grid/SignedTape.lean). See the [limits of this model](COMPLEXITY.md).

The [common comparison tests](Proofs/Grid/SignedCriteria.lean) apply to all five problems. For width two, [implication paths](Proofs/Grid/BoundedPaths.lean) handle constants outside the active window. For Horn or dual Horn constraints, [forward chaining](Proofs/Grid/SignedHorn.lean) has a [polynomial scan budget](Proofs/Grid/SignedHornWork.lean). One-sign inputs admit direct [containment checks](Proofs/Grid/SignedMonoSearch.lean) and [translation tests](Proofs/Grid/SignedMonoInvariant.lean).

### Section 7.3. Whole figures

For a full truth table, [budgetBound](Proofs/Grid/IsolationApproximation.lean#L207) and [budgetAttained](Proofs/Grid/IsolationApproximation.lean#L223) give the minimum disagreement at any budget, including zero. The [unrestricted formula](Proofs/Grid/IsolationApproximation.lean#L244) includes the empty image. See `unrestrictedBound` and `unrestrictedAttained` immediately below it. [Grid.Approximation.greedy](Proofs/Grid/SelectionCost.lean#L20) uses repeated maximum scans and counts normalization calls, key comparisons and comparisons on stored gains. This count does not model a sorting implementation or a full machine run. The next problem changes both the rule class and the objective.

### Section 7.3. Exact agreement

**Proposition 17, machine statement.** [SingleTargets](Proofs/Grid/SingleTargets.lean) proves `Grid.SingleTape.proposition17` for both rule classes. It pairs membership in [InNP](Proofs/Grid/LanguageClock.lean) with reductions from every language in the same class. The longer path through matching and table generation establishes hardness directly. The shorter argument through Min-DNF also preserves the optimum for approximation.

**Proposition 17.** Adding two prescribed black endpoints gives the [row reduction from Min-DNF](Proofs/Grid/ComplexityGridMin.lean#L157). For full searches and for searches with specified shifts, the same budget works in both directions, including zero. The [certificate formula](Proofs/Grid/VerifierScreens.lean#L61) and the [indexed verifier](Proofs/Grid/VerifierUniform.lean#L85) check the dictionary against the truth table. See the [verification costs](Proofs/Grid/VerifierUniform.lean#L60) and [certificate layout](VERIFIER.md).

### Conditional transfers in the block model

Lean checks the programs for the [3-CNF reduction](Proofs/Grid/RouterUniform.lean#L75) and the [Min-DNF reduction](Proofs/Grid/RouterUniform.lean#L87), their [address bounds](Proofs/Grid/RouterComposition.lean#L8) and [polynomial composition](Proofs/Grid/RouterTransfer.lean#L20). The two hardness transfers have explicit hypotheses.

| Conclusion | Premise named `base` |
| --- | --- |
| [`theorem16_hardness`](Proofs/Grid/RouterComposition.lean#L67) | `Hard (chained R) K clauseInput` for 3-CNF unsatisfiability |
| [`proposition17_hardness`](Proofs/Grid/RouterComposition.lean#L72) | `Hard (chained R) K tableInput` for Min-DNF with a truth table |

[`Hard`](Proofs/Grid/RouterTransfer.lean#L40) quantifies over all problems in the class `K`. [`Chain`](Proofs/Grid/RouterComposition.lean#L43) allows a computation in the base model `R` followed by finitely many block programs with matching layouts. The paper uses Karp and Allender et al. for the source problems. The direct proofs construct the reductions from the underlying machines and require no simulation hypothesis for the block model. The [coverage notes](PROOFS.md) explain the scope of the NP- and coNP-completeness claims.

## Examples and specializations

[LayerTest](Proofs/Grid/LayerTest.lean) compares two functions with equal extreme layers. [RowTest](Proofs/Grid/RowTest.lean) separates the box and start obstructions and proves the white parity and endpoint examples. [TwoAxisTest](Proofs/Grid/TwoAxisTest.lean) distinguishes lexicographic and coordinate minima, allows arbitrary representatives in Proposition 5 and evaluates the two face terms for successive side lengths. [WhiteSpecializations](Proofs/Grid/WhiteSpecializations.lean) reduces the divisor sum to the row and binary cube formulas.

## Appendix B

**Theorem 18.** The [counting theorem](Proofs/Grid/ShortestCountMain.lean) concerns sets of terms. Both colours force a unique shortest DNF. For one colour and at least two prescribed cells the count is three to the power of the edge count. The refinement by excess literals selects and orients a subset of edges. For a singleton mask the [arc construction](Proofs/Grid/ShortestCountFormulas.lean) gives exactly the [acyclic directed graphs](Proofs/Grid/ShortestCountDAG.lean) on the labelled positions, with excess equal to arc count.

## Appendix D

[Conditional probabilities](Proofs/Grid/WhiteProbability.lean) proves the gap and equality criterion for every permitted set of start counts with minimum w. This includes both equality to w and the lower threshold w. [Deletion of least points](Proofs/Grid/OverlapBound.lean) bounds the number of displacements with small loss. [Geometric summation](Proofs/Grid/OverlapSum.lean) and [the finite result](Proofs/Grid/OverlapFinal.lean) give the improved error estimate with factor 9. The approximation theorem in Appendix E concerns exact agreement with a variable rule count. The [bounded dictionary problem](#section-73-whole-figures) minimizes the number of errors at a fixed budget.

## Source machines and the two targets

[Scan programs](Proofs/Grid/ScanTheorem.lean) specify the upper tests of Theorem 16. The [common source](Proofs/Grid/TableauTargets.lean) for its unrestricted case and Proposition 17 starts with recognition by a nondeterministic one-tape machine within a polynomial deadline. Its tableau gives an explicit three-literal formula. For Proposition 17 this formula goes through [three-dimensional matching](Proofs/Grid/ThreeMatchingGenerated.lean) to a [total truth table](Proofs/Grid/TripartiteTable.lean) with a term budget. See [computational scope](COMPLEXITY.md) for what the size bounds measure.

## Input and output formats

[Raw lists](Proofs/Grid/ScanDecide.lean) allow repeated and inconsistent terms. The [path checker](Proofs/Grid/ScanWalkIndexed.lean) reads choices individually. A [coordinate comparison](Proofs/Grid/ScanDigitsInput.lean) reads a framed bit tape. For the other direction see the [configuration graph](Proofs/Grid/LogGraphReduction.lean) and [time-layered circuit](Proofs/Grid/TimeCircuitPolynomial.lean). The [table construction](Proofs/Grid/PipelineTable.lean) sends the three-literal stream through an explicit binary parser. The [composed schedule](Proofs/Grid/CookCostComposition.lean) starts at the listed machine and covers the wide tableau, the binary formula and the matching and printing stages.

## Physical scans and padded rectangles

[Addressed tests](Proofs/Grid/PhysicalPlain.lean) use cell references and signed coordinate queries. [Mixed scans](Proofs/Grid/PhysicalSchedule.lean) include the path checker, Horn and dual-Horn propagation and a counterexample verifier. The bounds apply to the specified node, input scan and word charges. The [cost guide](COMPLEXITY.md) describes the remaining interfaces.

[Unit-axis transport](Proofs/Grid/UniformTransportSequences.lean) handles all three masses and the two regimes of conditional probabilities. In the formulation with a designated longest axis the dimension is positive. A finite initial segment is immaterial for the limit.

## Serialized programs

The [dispatch table](Proofs/Grid/NumericSign.lean) uses the sign limits to choose a program. [FlowLetters](Proofs/Grid/FlowLetters.lean) implements local choices using a single stream. [BookTapeQuery](Proofs/Grid/BookTapeQuery.lean) and [BookTapeCorrect](Proofs/Grid/BookTapeCorrect.lean) give bit access to coordinates and repeated references. The configuration and circuit generators have [graph](Proofs/Grid/GraphTapeExecution.lean) and [circuit](Proofs/Grid/CircuitTapeReduction.lean) output theorems.

[CookBitTargets](Proofs/Grid/CookBitTargets.lean) relates the two generated instances to bounded machine acceptance with their respective polarities. [BudgetVerifyComplete](Proofs/Grid/BudgetVerifyComplete.lean) proves both directions for the two serialized certificate verifiers. Their costs are specified in [COMPLEXITY.md](COMPLEXITY.md).

## Compiled decisions and binary reductions

* [WireTargets](Proofs/Grid/WireTargets.lean) and [DispatchTheorem](Proofs/Grid/DispatchTheorem.lean) give correctness, a certificate bound and a bound on the stack of the outer program on a valid input directory.
* [RowOccurrence](Proofs/Grid/RowOccurrence.lean) transfers raw occurrence counts and signs to the one-dimensional screen. See [GraphRunSpace](Proofs/Grid/GraphRunSpace.lean) and [CircuitRunResult](Proofs/Grid/CircuitRunResult.lean) for the signed generators.
* [CookBitSignedRunPolynomial](Proofs/Grid/CookBitSignedRunPolynomial.lean) bounds the cost of the signed polynomial reduction. [CookBitFinal](Proofs/Grid/CookBitFinal.lean) connects the printed budget and table to the bounded verifier.

## Directory and call costs

* [FetchTargets](Proofs/Grid/FetchTargets.lean) bounds control, local directory movement and the main simultaneous register allocations. [FetchTime](Proofs/Grid/FetchTime.lean) chooses the polynomial from the program before seeing the input.
* [DirectoryReduction](Proofs/Grid/DirectoryReduction.lean) connects the raw sign and width bounds and all five decisions to the graph, circuit and tableau producers. [DirectoryCost](Proofs/Grid/DirectoryCost.lean) also charges the two passes on the polynomial signed output.
* [BudgetRunEdgePolynomial](Proofs/Grid/BudgetRunEdgePolynomial.lean) bounds the reducer and the verifier using actual binary matching enumeration.

## Fixed languages and the bit input

* [StaticCompiler](Proofs/Grid/StaticCompiler.lean) translates each outer test to a closed script that is independent of every input size. [StaticCommand](Proofs/Grid/StaticCommand.lean) gives its local scripts. The expansion theorems identify the instructions with the direct algorithm.
* [DirectTargets](Proofs/Grid/DirectTargets.lean) gives recognition for all five problems, the sign bounds, total width two, unrestricted width and whole figures. [DirectRow](Proofs/Grid/DirectRow.lean) works on the exact output strings. [LiveTargets](Proofs/Grid/LiveTargets.lean) gives resource bounds on the equivalent controller, including the witness and the additional simultaneous meters.
* The [source languages](Proofs/Grid/LanguageClock.lean) fix a machine and its constants before the input. [Graph and circuit](Proofs/Grid/LanguageReductions.lean) and [negative acceptance](Proofs/Grid/LanguageComplement.lean) connect them to the five decisions. [Budget membership](Proofs/Grid/LanguageBudget.lean) and [rectangular hardness](Proofs/Grid/LanguageRectangle.lean) give the two directions of Proposition 17 in the stated cost model, including the prefix for the general rectangular format.

## Recognition on arbitrary bit strings

* [RectReader](Proofs/Grid/RectReaderDecision.lean) and [RecognizeTargets](Proofs/Grid/RecognizeTargets.lean) cover the input convention, including positive dimension, repeated literals, contradictory terms and invalid words. [RecognizeHard](Proofs/Grid/RecognizeHard.lean) proves the graph, circuit and negative acceptance reductions to this language on one row.
* [StaticExecFile](Proofs/Grid/StaticExecFile.lean) runs the closed scripts directly. [StaticFrames](Proofs/Grid/StaticFrames.lean) bounds the two simultaneous address environments. See [LiveProbeTargets](Proofs/Grid/LiveProbeTargets.lean) for cumulative vector probes on the equivalent interpreter.
* [LanguagePositive](Proofs/Grid/LanguagePositive.lean) and [LanguageOptimizer](Proofs/Grid/LanguageOptimizer.lean) specialize the budget and optimization problems to positive dimension.

## Nested execution and a fixed certificate program

* [GuardRunPolynomial](Proofs/Grid/GuardRunPolynomial.lean) measures the input guard. [StaticBinaryInput](Proofs/Grid/StaticBinaryInput.lean) passes its output header to the controller. [StaticBinaryDecision](Proofs/Grid/StaticBinaryDecision.lean) proves the result on all words and the joint bound on input movement, loop steps and witness length. [StaticChargeSpace](Proofs/Grid/StaticChargeSpace.lean) describes simultaneous control storage.
* [FiniteSyntax](Proofs/Grid/FiniteSyntax.lean) specifies a closed first-order instruction set. [FinitePolynomial](Proofs/Grid/FinitePolynomial.lean) bounds the interpreter and its output. [FixedCheckVerifier](Proofs/Grid/FixedCheckVerifier.lean) supplies a single finite program for all parsed inputs and binary certificates. [FixedCheckMembership](Proofs/Grid/FixedCheckMembership.lean) gives its composition rule for an input parser in this instruction set.

## Physical logarithmic-space machines

* [PlainRun](Proofs/Grid/PlainRun.lean) proves deterministic logarithmic space for one-sign inputs and for unrestricted recognition of one whole figure. [LBankCompiler](Proofs/Grid/LBankCompiler.lean) implements a fixed expression on work tapes initialized from the bare input by [LBankBoot](Proofs/Grid/LBankBoot.lean).
* [RSpacePathFinal](Proofs/Grid/RSpacePathFinal.lean) proves the NL upper bounds on all bit strings. [RSpaceReconstruct](Proofs/Grid/RSpaceReconstruct.lean) reconstructs a witness on an arbitrary reachable prefix. [TrackGraph](Proofs/Grid/TrackGraph.lean) compiles the work tapes to the one-tape source definition.
* [ClosedGraphReduction](Proofs/Grid/ClosedGraphReduction.lean) proves the exact output from each such source and bounds space until the transducer halts. [ClassificationHard](Proofs/Grid/ClassificationHard.lean) states NL hardness and both coNP completeness results.
* [GapFractions](Proofs/Grid/GapFractions.lean) gives the examples with gaps 1/10 and 3/6 in Appendix D.1, counting distinct functions.

## Single-tape membership and register programs

* [SingleTargets](Proofs/Grid/SingleTargets.lean) states Proposition 17 and the P and coNP membership results of Theorem 16. [SingleBridges](Proofs/Grid/SingleBridges.lean) converts a realized predicate into the listed machine models of [LanguageClock](Proofs/Grid/LanguageClock.lean). [SingleCompiler](Proofs/Grid/SingleCompiler.lean) supplies the forced evaluation and its polynomial deadline.
* [RegisterDecision](Proofs/Grid/RegisterDecision.lean) produces one fixed register program per recognition language. [RGuardValid](Proofs/Grid/RGuardValid.lean) compares its file guard with the raw parser. [RFinite](Proofs/Grid/RFinite.lean) covers the deterministic and counterexample cases used in the polynomial-time proofs.
* [ClosedGraphCheck](Proofs/Grid/ClosedGraphCheck.lean) evaluates the edge predicate on physical work tapes, subject to the given register layout. [ClosedBootWords](Proofs/Grid/ClosedBootWords.lean) reads the file length and constructs its first registers.

## Ordinary machines and local tape operations

* [PortFinal](Proofs/Grid/PortFinal.lean) is the entry point for Proposition 17, the greedy bound and the polynomial hardness reduction of Theorem 16. [PortBudget](Proofs/Grid/PortBudget.lean) and [PortTargets](Proofs/Grid/PortTargets.lean) give the input and output contracts. The lower approximation transfer is in [GreedyRunPhysicalFinal](Proofs/Grid/GreedyRunPhysicalFinal.lean).
* [FiniteCoreLower](Proofs/Grid/FiniteCoreLower.lean) eliminates derived operations. [FiniteLower](Proofs/Grid/FiniteLower.lean) constructs the finite stack implementations. [PortClock](Proofs/Grid/PortClock.lean) adds the input, output and polynomial deadline for a single bit machine.
* [ClosedTargets](Proofs/Grid/ClosedTargets.lean) bounds all reached work tapes of the two logspace writers. [ClosedGraphDecode](Proofs/Grid/ClosedGraphDecode.lean) identifies the decoded configuration indices and [ClosedPrintWords](Proofs/Grid/ClosedPrintWords.lean) the header output. For the complete output proofs and their use in the classification, see [ClosedGraphReduction](Proofs/Grid/ClosedGraphReduction.lean), [ClassificationGates](Proofs/Grid/ClassificationGates.lean) and [ClassificationFinal](Proofs/Grid/ClassificationFinal.lean).

## Programs on bit strings

* The two-pass [graph and circuit writers](Proofs/Grid/WriterRunExecution.lean) count terms and print the directory and body. Their scoped register budgets include active and suspended register banks. See [computational scope](COMPLEXITY.md) for what the scoped interpreter leaves implicit.
* [FixedParseComplete](Proofs/Grid/FixedParseComplete.lean) supplies the file parser in the finite program algebra. [FixedDecisions](Proofs/Grid/FixedDecisions.lean) gives unconditional existence of the verifier and the greedy optimizer in this algebra.
* [FixedCookSource](Proofs/Grid/FixedCookSource.lean) implements the entire bounded history and conversion to numbered triples. [FixedMatchingEngine](Proofs/Grid/FixedMatchingEngine.lean) and [FixedBudgetResult](Proofs/Grid/FixedBudgetResult.lean) compile the matching and table steps. [FixedMatchingResult](Proofs/Grid/FixedMatchingResult.lean) proves both directions of Proposition 17 in the stated source and target models. Outputs have a single axis even on no-instances.

## Appendix E

**Reducing the candidate list.** [PrunedCandidates](Proofs/Grid/PrunedCandidates.lean) keeps at most one rule per placed mask and black subset. For specified positions it takes every safe shift. For full searches it requires every feasible shift to be safe. `prunedDescriptions_card_le` and `prunedTables_card_le` each give the bound $3^n-1$. The lemmas `prunedTables_subset_eligible` and `eligible_dominated` show that the retained rules are safe and that they cover at least as much as the rules they replace. Theorem `pruned_budget_iff` gives equivalence at each budget, including zero. Theorem `pruned_optimum_exists` gives an optimal cover for a nonempty anchored window and a table on that window. The machine and time bounds below use the original full enumeration.

The row optimizer in [ApproxRunTransfer](Proofs/Grid/ApproxRunTransfer.lean) is required only on positive arities. For a Min-DNF input of arity m, it is called on a row of length m + 2. The Min-DNF specification includes arity zero.


[GreedyRunStreamTransfer](Proofs/Grid/GreedyRunStreamTransfer.lean) isolates a machine hypothesis in an intermediate transfer. [GreedyRunPhysicalFinal](Proofs/Grid/GreedyRunPhysicalFinal.lean) discharges it with a single ordinary clocked machine. [GreedyRunTemplateWitness](Proofs/Grid/GreedyRunTemplateWitness.lean) proves that an optimal response is representable on every positive arity. The cited inapproximability theorem is external.

[GreedyRunPolynomial](Proofs/Grid/GreedyRunPolynomial.lean) uses a binary rectangle header and a full table, and prints descriptions in the format of the budget verifier. The bound includes the input dimensions and the size of the output.

[ApproxRunMachine](Proofs/Grid/ApproxRunMachine.lean) states an executable transfer and the conditional lower bound with its external premise. [ApproxRunPrecompute](Proofs/Grid/ApproxRunPrecompute.lean) obtains the exact finite catalogue used at small arities.

The [greedy algorithm](Proofs/Grid/GreedyCoverFinal.lean) covers all positive rows and no negative row. Overlaps are allowed. The [output procedure](Proofs/Grid/GreedySerialResult.lean) returns actual rule descriptions and proves that evaluating them recovers the greedy table cover. The bound compares the number of tables with the smallest possible exact cover in either class. The zero table gives the empty list. The [factor transfer](Proofs/Grid/ApproxTransferOutput.lean) removes the endpoints from a valid output, treating small arities separately. It does not prove the Khot–Saket hardness theorem or the runtime of an external approximator.

## Other proofs and examples

- **Appendix B.** Minimizing the term count alone can give [several shortest DNFs](Proofs/Grid/IsolationShortest.lean#L188).
- **Appendix C.** The [transverse sum](Proofs/Grid/Estimates.lean#L96), [growing cross-sections](Proofs/Grid/EstimatesConsequences.lean#L66) and [face estimates](Proofs/Grid/Corrections.lean#L16) support the asymptotics. See [the estimates guide](ESTIMATES.md).
- **Figures 1 and 2.** Check [four matches](Proofs/Grid/Illustrations.lean#L17), the [22 accepted words](Proofs/Grid/IsolationExamples.lean#L138) and the [weight histogram and two extreme layers](Proofs/Grid/Illustrations.lean#L31).
- **Tables 1–2 and related results.** Check the [four-cell examples](Proofs/Grid/IsolationExamples.lean#L34), [rounding](Proofs/Grid/Percentages.lean#L126) for [all four squares](Proofs/Grid/Percentages.lean#L105), dictionaries of [whole figures](Proofs/Grid/IsolationMinimum.lean#L35) or [template searches](Proofs/Grid/IsolationPatches.lean#L162), and [nine membership patterns](Proofs/Grid/IsolationPatterns.lean#L53) with [their counts](Proofs/Grid/IsolationPatterns.lean#L187).
