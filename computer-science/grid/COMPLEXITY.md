# Recognition and minimization in Lean

For the direct machine statements see [Theorem 16](Proofs/Grid/ClassificationFinal.lean) and [Proposition 17](Proofs/Grid/SingleTargets.lean). For the truth-table algorithm start with [Proposition 15](Proofs/Grid/TruthTable.lean). Intermediate accounting models below describe individual parts of the proofs.

## Truth tables and shift lists

`Grid.Recognition.DFS.proposition15_scan` combines the two scans, the candidate,
the final comparison and the principal resource counts. The parameter
`Grid.Complexity.Mode` selects `Grid.searches`, `Grid.fullSearches` or `Grid.patches`.
These are exactly the three finite families used in the enumeration proofs.
The theorem applies to a nonempty rectangular grid with any finite axis
type. The positive entries of the input table are a finite set of supports.

* `Grid.ShiftList.Store.uninitialized` quantifies over both initial arrays.
  The occupied prefix invariant proves that the two lookups detect exactly
  the duplicates. Address validation is a parameter.
* `Grid.Recognition.Scan.summary_eq` identifies the results of two successive
  first-hit scans with the extreme support families. On a single occupied
  layer, the second scan reuses the first result.
* `Grid.Recognition.recover_table` recovers the normalized triple. For either
  nonempty colour, locate the origins of its translates. The origin of this
  set differs from the origin of a chosen copy by the translation needed to
  put the copy in the frame anchored at the shift set. Align both colours
  that way and normalize their union. This avoids sorting the two lists.
* `Grid.Recognition.DFS.runTest_spec` characterizes the returned triple.
  `grid_test` proves that acceptance is equivalent to membership.

The following statements are in `Grid.Recognition.DFS`.

| Result | What the proof checks |
| --- | --- |
| `execute_eq` | Direct recursion with a consumer agrees with the leaf sequence of the trace. |
| `rank_exact`, `full_exact` | A rank traversal generates exactly its rank. The full traversal reaches every image with the right mask of surviving shifts. Neither traversal repeats an address. |
| `rankExec_eq`, `compare_exec` | The bounded list collector realizes one rank scan. A second consumer compares the interior ranks using the live masks at the leaves. |
| `buffer_sizes`, `stored_prefix` | A successful pair of buffers contains exactly the two extreme lists. After any accepted prefix of the stream, the buffer has at most n supports. |
| `initial_reads_bound`, `checked_reads` | The probe schedule has no duplicates and length at most 2ⁿ. This also covers a negative input that reaches the final comparison. |
| `visits_bound` | The sum of traversal calls is less than 10 · 2ⁿ, including tests at pruned branches. The bound charges a full final traversal even on early rejection. |
| `setup_and_scans` | For any fixed setup polynomial bounded by c nᵏ, the resulting charge is at most d + c(kᵏ + 10)2ⁿ, given cost at most c per traversal call. The metered version below specializes this estimate. |
| `word_transition`, `frame_inj` | Shift-mask intersections are bitwise ANDs. An image prefix, a live mask, two counters and a branch bit fit in five screen words. |
| `description_words`, `axis_fits` | The normalized description is recoverable from three words. Every active axis length fits a counter. |
| `screen_registers`, `bits_linear` | The depth-first stack has at most n+1 frames. The listed traversal arrays, buffers, frame slots, candidate and retained lengths have at most 11n+10 screen-word slots. |

The probe lists and traversal trees specify observations. The recursion
`execute` directly invokes the consumer without first constructing these
objects. `observed` includes the first excess hit of a failed scan.
The final comparison is charged for all interior addresses even if it
terminates early.

`Grid.Recognition.exact_probe` proves the deterministic lower bound.
`Grid.Recognition.sharp_grid` with `classes_admit` proves the exact randomized
probe bound. Each seed selects a finite binary decision tree, allowing
adaptive and repeated queries. The upper bound uses a three-outcome seed.
Probabilities range over a linearly ordered field. The lower bound
quantifies over all finite seed spaces.

## Accounting for setup

`Grid.Recognition.Setup.proposition15_metered` proves that the charged
recognizer returns the same description and decision. Its charge is at most
d + (100 · 6⁶ + 10)2ⁿ. Here d counts the initial side-length scan.
The rest counts coordinate scans and traversal calls. These are different
kinds of work. The constant in this sum has no claim to optimality.

* `coords_eq` and `recover_common` show that the candidate arithmetic needs
  only the nontrivial axes and one representative of all unit axes.
  The latter can be omitted when there are no unit axes. The proof covers
  candidates that fail validation.
* `check_eq` uses scans of the two supplied lists and the allowed starts.
  Full shifts and rectangularity are checked by two cardinality products.
  `sizes_compressed` justifies omitting unit factors. `count_registers`
  bounds both products by the number of cells after validation.
* `origin_visits`, `occurrence_visits`, `feasibility_visits` and
  `mask_visits` bound the comparison domains by the lengths of those
  actual lists and supports. `mask_scan` identifies the bits computed by
  the mask scans. `from_buffers` applies the setup estimate to both
  buffers of the capped recognizer.
* The meter charges full cross scans, including list terminators.
  It allows a fresh scan of the retained lengths for every coordinate
  of a point. `meter_bound` bounds setup by 50(n+1)⁶ coordinate visits.
  This estimate is deliberately conservative.

## DNF input

`Grid.Succinct` represents each consistent term by two disjoint supports.
Finite sets merge repetitions, and `clean_prune` removes contradictory terms.
The candidate comes from the terms themselves. `Grid.Recognition.screen_DNF`
connects the width-two search test to the same three counted families.
`figureDict_test` covers dictionaries of complete figures.
`figure_search` selects a witness for the single-figure criterion at
every width.

A forbidden assignment represents one CNF clause. `Grid.Succinct.Solver`
eliminates variables by taking pairs of residual forbidden assignments.
`decide_sat` proves correctness, including variables fixed to zero outside
the window. `polynomial` bounds the clause inspections and attempted pairs
on width-two inputs. `search_bound` and `dictionary_bound` sum these costs
over all calls. For m initial clauses the pool throughout elimination
has at most (2m + 1)² distinct clauses.

## Reductions on finite screens

`Grid.Complexity.Row` uses Unit as the axis type. Variable i on a zero-based
row occurs at coordinate i+1. Theorems `search_equiv`, `figure_equiv`,
`cover_equiv` and `dnf_equiv` identify the row predicates and budgets with
their finite-grid counterparts. `Related.placement` identifies individual
matches. The conversions allow n = 0 where relevant.

* `finite_search_unsat` and `finite_figureDict_unsat` prove the reduction from
  unsatisfiability of 3-CNF. The cleaned grid DNF has width at most three,
  m + k + 3 variables and at most m + 3k + 4 terms.
* `finite_grid_reduction` transforms a table by translating every accepted
  support one step and adjoining both endpoints. It preserves every DNF
  budget for either choice of the shift convention. `fourfold_grid` gives
  the table expansion. `finite_patches` identifies the patch threshold with
  the number of accepted inputs.

For an arbitrary nonempty screen, `Grid.Certificate.certificate` bounds
the number of rules by the smaller of the budget and the table length.
`bits_injective` encodes a rebased rule using two masks and one bit per
ordered pair of cells. `full_check` tests completeness by differences of
cell pairs. `scan_size` bounds the product of the loop domains.

`Grid.Complexity.Projection` gives bit-level layouts for both maps. At each
fixed shape, each output bit is a constant or one specified input bit.
`tableCopy` copies the binary threshold unchanged. `clauseCopy` uses
incidence vectors for signed literals and an explicit indexing of gadget
clauses. The respective span bounds are 4s and 80s² for input span s,
including the size parameters in unary. `copy_traffic` counts bit reads and
writes. `Copy.thenCopy` composes projections. `table_transfer` and
`clause_transfer` transfer a supplied hardness hypothesis under closure of
its reduction criterion under postcomposition with the given map.

## Companion modules

* [RouterComposition](Proofs/Grid/RouterComposition.lean) checks uniform
  address generation and composition. `Grid.Routing.safe_addresses`
  verifies the meaning and bounds of the flat addresses.
  `gadget_runtime` and `guard_runtime` bound the two fixed programs.
  `theorem16_hardness` and `proposition17_hardness` transfer a base
  hardness assumption through the composed programs.
* [SuccinctCostRaw](Proofs/Grid/SuccinctCostRaw.lean) starts from raw literal
  lists. `Grid.SuccinctCost.figure_raw`, `dictionary_raw` and
  `search_raw` include input preparation in the decision and verification
  costs.
* [VerifierScreens](Proofs/Grid/VerifierScreens.lean) provides the budget
  verifier. `Grid.Verifier.rectangular_verifier` bounds witness length
  and circuit cost and proves the accepting-witness equivalence on a
  rectangular screen.

## Scope of these results

The resource proofs above count mathematical registers, traversal calls,
set sizes, SAT elimination operations and logical bit traffic. In particular,
the 11n+10 bound applies to the explicitly listed slots in `Slots`.
The RAM interpretation uses the paper's unit-cost word operations.
The setup meter counts visits to explicitly bounded scan domains. It
does not expand coordinate arithmetic, address decoding, register allocation
or the handling of intermediate rejected candidates into machine instructions.
Several finite choices, such as a traversal order, are noncomputable in Lean.
The direct machine reductions below give independent proofs. They compile the source problems from an arbitrary machine with the stated resource bound.

## Sign bounds and the output tape

The upper tests in [SignedCriteria](Proofs/Grid/SignedCriteria.lean) try input indices for each colour. For a fixed admissible pair all relevant implications must hold. In the width-two case unsatisfiability means an empty active clause or two paths, each of length at most twice the active cell count. Horn clauses use bounded propagation. The one-sign tests require only term containment and translated extremal supports. The general case states the witness condition. These correctness results alone do not measure memory for generating the tests.

[SignedMachine](Proofs/Grid/SignedMachine.lean) reads six integer fields with finite control. Each expression is a fixed sequence of stack operations using constants, reads and addition. Each input record takes at most 34 expression and write operations. The cost includes an end marker for each output term. [SignedEmit](Proofs/Grid/SignedEmit.lean) identifies the emitted terms. [SignedTape](Proofs/Grid/SignedTape.lean) charges each record of the list, including repeats. For input measure N the bounds are 2N records, 68N charged operations and at most 34 stack integers of at most `N.size + 6` bits. For graphs N counts vertices and edge records plus four. For circuits it counts gates plus four. For formulas it counts variables and clauses plus four.

[SignedReductions](Proofs/Grid/SignedReductions.lean) links the output tape to all five target predicates. The sign and width bounds are stated after cleaning. The input here consists of typed records. Parsing a binary stream and simulating the record program on a conventional tape machine are outside this result. The source hardness assumptions in the older transfers remain unchanged.

## From bounded computations to both output instances

[CookTableauNormalize](Proofs/Grid/CookTableauNormalize.lean) allows acceptance at any time up to the deadline. Loops added only at the accepting state give an exact-length run. The signed tape band contains all reachable cells. [Local clauses](Proofs/Grid/CookTableauCorrect.lean) enforce a unique symbol per cell, a head, a state and the chosen transition at each step. The reverse proof reconstructs a legal history from any satisfying assignment. The construction splits wide clauses using fresh variables and bounds both variables and three-literal clauses. The deadline must itself be polynomial in the input length for the resulting size bounds to be polynomial.

[The two targets](Proofs/Grid/TableauTargets.lean) consume that formula. The first map tests its unsatisfiability through the signed row problems. For the second, [matching](Proofs/Grid/ThreeMatchingLabelled.lean) encodes satisfiability by variable cycles and clause slots. Complementary bit pairs encode the three parts. The partial table becomes total using parity and two guards, with one extra term per undefined row. A family that misses a vertex yields a fixed negative instance. The row construction preserves the resulting decision for both rule classes. These correctness and output bounds do not count all bit operations used to generate the instances.

[ScanTheorem](Proofs/Grid/ScanTheorem.lean) specifies a finite program for each upper test, the direction of acceptance, the number of leaf visits, and storage bounds for frames and paths. Only the unrestricted engine accepts the complement. The scan semantics uses propositions over a clean input. The frame bounds are cardinality codes. Filtering raw rows, coordinate arithmetic, input rescans, and a bitwise implementation of the primitives require additional work.

## Raw scans and source generators

[ScanRaw](Proofs/Grid/ScanRaw.lean) and [ScanDecide](Proofs/Grid/ScanDecide.lean) take signed lists on an explicitly enumerated screen. A consistent term is addressed by its occurrence. Multiple occurrences of the same term can be visited repeatedly. A last-occurrence test counts distinct literals. Position tests scan both projections. Plain and Horn modes take a unit argument at each comparison. The other modes accept when local choices succeed. A [positive-use theorem](Proofs/Grid/ScanStrategy.lean) permits a successful local witness to be reused. A strategy is an existential description of the choices. Storing the entire strategy would exceed the intended logarithmic space.

[Path verification](Proofs/Grid/ScanWalkIndexed.lean) uses two cursors, a counter, a direction and a tag. Both paths can stop early. A separate [coordinate tape](Proofs/Grid/ScanDigitsInput.lean) realizes equality of two bounded-length signed sums with one input pass per term per axis. The header includes unit axes. The raw interpreter still calls the point operations directly. Its full work bound needs a composition of these primitives, the nested scans, and the witness readers.

For NL the [source machine](Proofs/Grid/LogGraphMachine.lean) has a read-only input and a bounded work tape. A [local edge test](Proofs/Grid/LogGraphLocal.lean) examines two configuration indices. For P a [deterministic source](Proofs/Grid/TimeCircuitMachine.lean) has a local three-cell rule. The circuit uses layers up to its polynomial deadline. Its accepting state must remain accepting at the deadline. The [signed reductions](Proofs/Grid/SignedReductions.lean) consume these outputs. These local bounds are intermediate. The complete bit transducers are treated below.

## Table output from a clause stream

[PipelineFormat](Proofs/Grid/PipelineFormat.lean) writes the clauses as address digits, most significant first, each followed by a sign token. Reading this stream preserves the formula even if the maximum variable label drops. The fixed-width, little-endian payload of [CookCostSerialization](Proofs/Grid/CookCostSerialization.lean) is a second format. The parser consumes the direct token stream, never this second payload. The [matching stage](Proofs/Grid/MatchCostPolynomial.lean) counts scans and word operations from parsed input through table and budget output. Sparse addresses are compacted by occurrences. Malformed strings return no instance. [PipelineTable](Proofs/Grid/PipelineTable.lean) proves that a machine's emitted stream parses, and that both budgeted classes recognize acceptance by the deadline. Its time bound starts at the parser and excludes building the tableau and writing the intermediate stream.

## Addressed test plans and the composed reduction

[PhysicalCompile](Proofs/Grid/PhysicalCompile.lean) gives each fixed test a grade independent of its input. A plan uses loops over the given cell directory and signed reference lists. A shift contributes two addresses to a coordinate query. Intermediate expressions may denote points outside the screen. Equality is evaluated by an axis-by-axis pass over the point tape. The grade bounds simultaneous control and query length. For grade g the execution tree has at most (B+4)^g nodes, where B bounds the dimension, number of cells, number of rows and each literal list length. [PhysicalBits](Proofs/Grid/PhysicalBits.lean) stores a raw frame in fifteen words, including both projection addresses for each temporarily placed term.

[PhysicalSchedule](Proofs/Grid/PhysicalSchedule.lean) charges suffix scans and consistency tests in addition to the nodes and point-tape moves. [PhysicalWalkCost](Proofs/Grid/PhysicalWalkCost.lean) also charges those index tests within local scans for a single path edge. The indexed witness reads at most four times the domain size plus three choices. The Horn charge measures propagation on the supplied constraint family. The indexed propagation and sequential reader below address constraint generation and the use of witnesses. An existential choice policy in the correctness proof is not a proposed work tape.

[CookCostComposition](Proofs/Grid/CookCostComposition.lean) now includes the cost of the wide tableau, numbering, transmission in the parser's actual format, matching and printing. [OutputDecoder](Proofs/Grid/OutputDecoder.lean) recovers the row width from the length of the truth table, and recovers the budget and the table itself. The round trip is proved on emitted instances. A recognizer on arbitrary bytes must also validate the table length. This polynomial is a list and word scan charge. A conventional bit-machine implementation needs to account for the word operations and data movements.

## Local choices and binary interfaces

[NumericRaw](Proofs/Grid/NumericRaw.lean) checks width and sign hypotheses on the two original lists. [NumericSign](Proofs/Grid/NumericSign.lean) selects the test for the fixed sign bounds. [HornMeter](Proofs/Grid/HornMeter.lean) uses a fresh Boolean vector in each round and charges a full previous-vector read at each addressed node. It generates its tests from the input. [NumericPath](Proofs/Grid/NumericPath.lean) toggles the sign of a cursor by its low bit.

[FlowLetters](Proofs/Grid/FlowLetters.lean) compiles the control to positive loops and branches. A width-two request consumes up to four times the cell count plus three tagged choices. A negative certificate uses one bit per cell per request. Both deterministic branches use an empty alphabet. Any accepting run is sound. For completeness there is an accepting prefix of bounded length that leaves every appended suffix intact. This is a separate theorem from the charge on indexed plans. [BookTapeCorrect](Proofs/Grid/BookTapeCorrect.lean) implements individual length, reference and coordinate reads on an explicit input. It guarantees the stated layout on well-formed tapes.

The [graph](Proofs/Grid/GraphTapeExecution.lean) and [circuit](Proofs/Grid/CircuitTapeReduction.lean) reductions write a common signed row format. Each signed literal has a tag and a fixed-width address. [Decoding](Proofs/Grid/CircuitTapeDecode.lean) recovers the cell count and term list.

[BudgetVerifyComplete](Proofs/Grid/BudgetVerifyComplete.lean) accepts a compact row or a rectangle with explicit side lengths and checks table length. The certificate bound for input length M is M times (2M + M²). It allows one colour pair and a placement matrix per record.

## Compiled decisions and binary reductions

[WirePort](Proofs/Grid/WirePort.lean) takes the bits of a valid directory. The input type supplies dimensions and a proof of the layout. [WireCount](Proofs/Grid/WireCount.lean) scans the suffix for later copies and compares positive against negative occurrences. [WireTargets](Proofs/Grid/WireTargets.lean) applies the programs to the actual lists. Binary witnesses are read sequentially. The deterministic branches take no advice.

[DispatchTheorem](Proofs/Grid/DispatchTheorem.lean) runs the compiled outer program of rank r for 2(M+4)^r ticks. At all times its framed stack uses at most (r+1) words of bit width size(4M+7). The stack length is supplied separately. A tick includes locating the instruction, which may force input accesses and local computations. This bound alone excludes instruction generation, nested tests, counters and the input reader.

[RowTransferAgreement](Proofs/Grid/RowTransferAgreement.lean) and [RowOccurrence](Proofs/Grid/RowOccurrence.lean) transport the row to a one-coordinate screen. Raw sign bounds are checked before removing duplicates or contradictory terms. [GraphRunSpace](Proofs/Grid/GraphRunSpace.lean) and [CircuitRunResult](Proofs/Grid/CircuitRunResult.lean) check register computations and signed outputs. The adapter below emits the corresponding framed directory.

[CookBitSignedRunPolynomial](Proofs/Grid/CookBitSignedRunPolynomial.lean) bounds preparation and emission of signed records from a listed source and a time bound. [CookBitFinal](Proofs/Grid/CookBitFinal.lean) connects the actual budget and table to the compact verifier. Binary row, point, hole and budget tests enter the cost. The following implementation replaces the matching enumeration by binary scans. These are source-level costs. They do not measure native Lean execution or establish a simulation by a fixed tape machine.

## Directory and call costs

Theorem 16 has two levels of dispatch. [FetchCompile](Proofs/Grid/FetchCompile.lean) reloads the next command from the saved stack. [StackRows](Proofs/Grid/StackRows.lean) counts the duplicate and conflict scans incurred in this process. A local call checks a cell, an edge, an empty clause, an update, a final assignment or an image. Each such job has height at most 38. [FetchLedger](Proofs/Grid/FetchLedger.lean) counts field trips, coordinate movement and calls. [FetchTargets](Proofs/Grid/FetchTargets.lean) states the decision theorem for the five tests and the whole-figure test on well-formed directories. The counters and exponents in its resource theorem are chosen independently of the input.

[FetchSpace](Proofs/Grid/FetchSpace.lean) includes the two control stacks and their clocks, numeric registers, path cursor, a choice and the query workspace. The assignment vectors are separate. The displayed occupancy does not include every auxiliary meter, and the movement charge excludes separate witness padding and vector traversal. The version of the interpreter here still has typed parameters for the directory. These results do not give a single elementary work-tape trace.

[RowBridgeMain](Proofs/Grid/RowBridgeMain.lean) replays the signed writer to determine the header, then writes the directory using one term at a time. This relies on exact replay for every output sink. [RegLocalBook](Proofs/Grid/RegLocalBook.lean) connects the bit writers with the directory queries. [RegLocalFrame](Proofs/Grid/RegLocalFrame.lean) includes the receiving adapter during selected arithmetic and seek operations. [DirectoryReduction](Proofs/Grid/DirectoryReduction.lean) checks raw signs before normalization, and gives the five decisions on exactly the printed bits. In the tableau case the membership predicate is the complement of acceptance by the supplied clock.

For Proposition 17, [BudgetRunEdgeCompose](Proofs/Grid/BudgetRunEdgeCompose.lean) verifies the result of enumerating triples and printing the guarded table. The [polynomial bound](Proofs/Grid/BudgetRunEdgePolynomial.lean) covers sparse labels, binary metadata, enumeration and verification for each fixed source. Typed finite indices and source-level list scans are still used in parts of the pipeline.

For Appendix E, [ApproxRunMachine](Proofs/Grid/ApproxRunMachine.lean) starts with finite clocked bit machines and closes the program language under the explicit guarded-table transformation. The result gives actual terms and uses an exact finite catalogue at small arities. The external Khot–Saket premise applies to that language. The direct construction in [GreedyRunPhysicalFinal](Proofs/Grid/GreedyRunPhysicalFinal.lean) below gives the transfer for ordinary clocked machines without appealing to a simulation of the extended language.

## Bit input and fixed source languages

[DirectGuard](Proofs/Grid/DirectGuard.lean) receives ordinary lists of bits for the directory and the witness. Its initial test checks numeric ranges. Theorem 16 promises a correctly listed rectangle. A truncated string can pass the numeric test alone. [DirectRun](Proofs/Grid/DirectRun.lean) proves agreement at every outer step with the metered interpreter on the promised inputs. [LiveTime](Proofs/Grid/LiveTime.lean) counts witness movement including padding and [LiveSpace](Proofs/Grid/LiveSpace.lean) adds the simultaneous meters. Individual vector lookups have movement bounds. Their cumulative movement is outside this charge. The finite scripts in [StaticScript](Proofs/Grid/StaticScript.lean) use cell and term names, sign field loops and single addressed vector tests. Their expansion is proved correct. The program bound is for the metered interpreter. It does not bound the allocation of the Lean evaluator on a higher-order tree.

The [source definitions](Proofs/Grid/LanguageClock.lean) use binary inputs and fixed machines. The space-bounded model has a read-only input and a work tape. The polynomial-time models use a two-sided tape and count acceptance by a fixed polynomial deadline. In the deterministic model accepting configurations stutter. [LanguageWriter](Proofs/Grid/LanguageWriter.lean) bounds the printed strings and [LanguageReductions](Proofs/Grid/LanguageReductions.lean) charges graph and circuit registers together with the adapter. [LanguageComplement](Proofs/Grid/LanguageComplement.lean) gives a single directory for all sign caps at least two.

[LanguageFrame](Proofs/Grid/LanguageFrame.lean) proves that a budget instance parses on both yes and no inputs. It computes the side header from the actual output. The rectangle reader also accepts an empty list of axes for a one-cell input. All row outputs have one positive side. [GreedyRunMeter](Proofs/Grid/GreedyRunMeter.lean) and [GreedyRunPolynomial](Proofs/Grid/GreedyRunPolynomial.lean) charge the finite schedules and output fields, with a word allowance for the list and set computations. The bounds on all these programs use the indicated scan and register models. A compilation of all operations to a common elementary machine is outside these results.

## Input validation and closed programs

[RecognizeTargets](Proofs/Grid/RecognizeTargets.lean) applies a stronger guard to the recognition languages. The guard checks the entire bit string, reconstructs the rectangle and verifies that the directory lists each point exactly once. It permits arbitrary ordering. Malformed inputs fall outside every target language. In the complementary test a malformed word therefore supplies an immediate reason for rejection of the original instance. [RecognizeHard](Proofs/Grid/RecognizeHard.lean) includes the raw width and sign bounds before simplification.

[StaticExecFile](Proofs/Grid/StaticExecFile.lean) uses scripts with a fixed set of instruction forms, concrete environments and a stack. It reconstructs the current instruction from the root at each step. [StaticFrames](Proofs/Grid/StaticFrames.lean) bounds the joint location frames of the calling and called programs. [LiveProbeTargets](Proofs/Grid/LiveProbeTargets.lean) adds cumulative vector movement on the earlier metered controller. These results do not yet give a single cost bound for the guard, nested execution and all primitive operations of the closed program.

In the optimization and budget languages a separate dimension check excludes the empty list of axes. [GreedyRunGuardMachine](Proofs/Grid/GreedyRunGuardMachine.lean) implements the extension of a truth table by a fixed guard. [GreedyRunStreamTransfer](Proofs/Grid/GreedyRunStreamTransfer.lean) separates this construction from the requirement that the composed algorithm admit an ordinary clocked implementation. The Khot–Saket result is used as an explicit external hypothesis.

## Nested calls and simultaneous storage

[StaticBinaryInput](Proofs/Grid/StaticBinaryInput.lean) starts the program on the header returned by the guard, or reports the appropriate bit for an invalid word. [StaticBinaryDecision](Proofs/Grid/StaticBinaryDecision.lean) gives one polynomial bound for this execution including guard visits, outer transitions, directory movement, assignment seeks, the allowance for nested calls and the length allowed for a witness. Each actual call is charged a full inner clock. The resulting bound is deliberately loose. It gives no useful estimate of running time for an individual file.

The two packed controls, environments, and five counters fit simultaneously under the hypotheses of [StaticChargeSpace](Proofs/Grid/StaticChargeSpace.lean). [StaticMemorySnapshot](Proofs/Grid/StaticMemorySnapshot.lean) and the related memory modules bound the live data at the indicated guard, directory, call and solver checkpoints, including saved values across a nested call. The scalar reservation also includes the previous allowances for the arithmetic workspace and cursor. [GuardRunFrame](Proofs/Grid/GuardRunFrame.lean) charges a guard counter alongside the reader payloads. These are bounds on the displayed frames and movements. A trace of every temporary allocation and a common tape implementation of all scalar steps are outside the statement.

## Row optimizer domain

[ApproxRunTransfer](Proofs/Grid/ApproxRunTransfer.lean) quantifies the template optimizer over truth tables of positive arity. Each call for an input of arity m uses a row of length m + 2. The Min-DNF target includes arity zero and uses a finite exact lookup for the small inputs.

## Fixed verification program

[FiniteSyntax](Proofs/Grid/FiniteSyntax.lean) uses bits, binary naturals, products, lists and options. A program is finite and chosen before the input. A safe loop traverses an explicit list. At each step the size increase of its running state is bounded by a fixed polynomial in the context and the current item, independent of the accumulated state. [FiniteMeasure](Proofs/Grid/FiniteMeasure.lean) charges a cubic allowance in input and output sizes for a primitive operation or a copy, and separately accumulates charges for actual calls. [FinitePolynomial](Proofs/Grid/FinitePolynomial.lean) bounds the meter of every safe program. The list and binary arithmetic primitives have specified charges. Their implementation by individual tape transitions is a separate question.

[FixedCheckRule](Proofs/Grid/FixedCheckRule.lean) implements the entire record test and acceptance comparison. [FixedCheckBody](Proofs/Grid/FixedCheckBody.lean) proves equality with the gate verifier even when the certificate has the wrong length. [FixedCheckVerifier](Proofs/Grid/FixedCheckVerifier.lean) proves existence of a single safe program for the parsed side list, budget bits, table and raw certificate. [FixedCheckMembership](Proofs/Grid/FixedCheckMembership.lean) proves the corresponding end-to-end conclusion conditional on a realization of the parser in that algebra. The parser premise is discharged in [FixedParseComplete](Proofs/Grid/FixedParseComplete.lean).


## Fixed programs and model boundaries

**Recognition.** [WriterRunTargets](Proofs/Grid/WriterRunTargets.lean) and [WriterRunExecution](Proofs/Grid/WriterRunExecution.lean) give the reductions from logspace computation and circuit evaluation with a two-pass output routine. The first pass counts the terms needed for the header. The second emits each term, using a write-only sink. The logarithmic bound holds for the serialized register payload at every reached interpreter state. The continuations of the scoped interpreter and the internal evaluation of its scalar functions are outside this measure. In particular this bound alone does not establish a bound on the workspace of arbitrary functions in the compute instruction.

**Minimum number of searches.** The source in [FixedMatchingResult](Proofs/Grid/FixedMatchingResult.lean) is a nondeterministic machine with a finite transition list and a polynomial deadline. A separate fixed program in [FiniteSyntax](Proofs/Grid/FiniteSyntax.lean) is constructed for each source before the input is given. The output is a valid one-axis rectangle with the same answer for either convention. The reverse direction gives a polynomial witness bound and a fixed verifier for arbitrary bit strings. Both bounds include the charge for the actual interpreter on their respective inputs. Primitive costs and closure under explicit list loops are as above.

**Approximation.** [FixedGreedyExhaustive](Proofs/Grid/FixedGreedyExhaustive.lean) uses any prescribed cell to encode displacements by their destinations. The resulting list has at most n times the cube of the table length before filtering. The optimizer returns serialized rules and [FixedGreedyOutput](Proofs/Grid/FixedGreedyOutput.lean) checks their coverage and approximation factor after decoding. The polynomial bound for this optimizer uses the finite program algebra.

For the lower bound the external Khot–Saket hypothesis is stated directly for ordinary clocked bit machines. [GreedyRunPhysicalFinal](Proofs/Grid/GreedyRunPhysicalFinal.lean) constructs such a machine for DNF minimization from one for the row problem. The signed-DNF output, small-arity catalogue, guarded table, simulated computation and polynomial deadline are part of the transfer. The cited theorem itself is external. [GreedyRunFullRowsExample](Proofs/Grid/GreedyRunFullRowsExample.lean) exhibits a valid machine response that is strictly larger than the optimum.


## Ordinary bit-machine results

[PortFinal](Proofs/Grid/PortFinal.lean) gives unconditional machine constructions for the following tasks. Each machine has finite control, a read-only input tape, a work tape and a write-only output. One transition reads the two current cells, updates the work cell and the two head positions, and emits at most one bit. Each polynomial deadline is fixed before the input is given.

* Proposition 17 uses the usual two characterizations of NP. The source of a reduction is a listed nondeterministic one-tape machine with a polynomial deadline. [PortBudget](Proofs/Grid/PortBudget.lean) constructs a polynomial-time bit-machine reduction to positive-dimensional rectangles, always outputting a valid one-axis instance. The upper direction uses a deterministic polynomial-time bit verifier with a polynomial witness bound on all instance strings. Both bounds apply to either rule class. The separate construction below compiles the same realized verifier to the listed source-machine definition.
* The verifier reads an instance x and a certificate w as a canonical pair with length 6|x| + 6|w| + 12. [PortCanonical](Proofs/Grid/PortCanonical.lean) characterizes the exact grammar. The machine is required to handle all canonical pairs with bounded witness, even if x is malformed. The grammar check on an arbitrary string presented in place of a pair is a separate function.
* [PortTargets](Proofs/Grid/PortTargets.lean) specifies a false status bit for an invalid greedy instance and a true status bit followed by the printed dictionary otherwise. For the coNP reduction a single emitted file works for all five recognition languages, width three and every pair of sign caps at least two.

The implementation proof passes through the core syntax, bounded stack traces and an ordinary machine simulation. [FiniteAdder](Proofs/Grid/FiniteAdder.lean) implements addition, truncated subtraction and comparison. [FiniteLowerFoldMachine](Proofs/Grid/FiniteLowerFoldMachine.lean) charges the actual body invocations, including inspection of the terminal tail. The stack and machine costs have their own bounds. The theorem asserts existence of finite code with a deadline. It does not specify practical exponents or a code extraction tool.

## Local tape bounds for the logspace reductions

[ClosedTargets](Proofs/Grid/ClosedTargets.lean) counts all allocated cells of a fixed number of binary work tapes from startup through every reachable prefix, including the short sizing counter. [ClosedGraphArithmetic](Proofs/Grid/ClosedGraphArithmetic.lean) and [ClosedCapacity](Proofs/Grid/ClosedCapacity.lean) cover arithmetic on actual tape slots and the header range. The physical output proofs below also establish this agreement, using versions with an extra tape alignment.


## Common membership and hardness definitions

[SingleTargets](Proofs/Grid/SingleTargets.lean) proves NP membership for each positive-dimensional budget language with the definition of NP used to quantify its source languages. The reduction prints a well-formed one-axis instance on every input. Recognition is in P when the smaller sign cap is one and the larger is at least two. The proof covers coNP membership for unrestricted files, width at most three and both sign caps at least two. The coNP lower reduction works simultaneously for the five targets.

[SingleProgram](Proofs/Grid/SingleProgram.lean) uses a finite alphabet on one two-way tape. A branch writes its guessed certificate after a separator, rewinds and simulates a fixed verifier compiled through symbol stacks. The deterministic version always stops guessing immediately. [SingleGuess](Proofs/Grid/SingleGuess.lean) recovers a finite guess on every accepting run. [SingleSteps](Proofs/Grid/SingleSteps.lean) proves that a false answer cannot subsequently accept. The verifier checks the length of the actual guess. The definition of NP asks for an accepting run by a polynomial deadline. It does not impose a separate halting condition on a branch that keeps guessing.

[RegisterDecision](Proofs/Grid/RegisterDecision.lean) fixes the program before either input string is chosen. Width and sign limits count literal occurrences in the encoded records before contradictory terms and repeated references are simplified. [RFinite](Proofs/Grid/RFinite.lean) gives polynomial finite programs for the modes used here. The logarithmic-space cases have separate tape implementations.

## Logarithmic workspace

The raw input is a bit string. The deterministic one-sign and whole-figure programs in [PlainRun](Proofs/Grid/PlainRun.lean) decide the respective languages with read-only input and one bounded work tape. Every reachable prefix extends to a stopped state. [TrackGraph](Proofs/Grid/TrackGraph.lean) encodes a fixed number of work tapes in one product alphabet, including a head marker on the first unallocated cell when required.

For NL membership, a request chooses a bit or the end of the witness. The end flag is permanent. A separate counter bounds the usable prefix. A packet stores the number of bits actually read as well as their value. The controller handles empty packets, truncated packets, padding and a budget of zero. [RSpaceChoiceTotal](Proofs/Grid/RSpaceChoiceTotal.lean) proves that each accepting branch gives a single witness. It also bounds the memory on rejecting branches. [RSpacePathFinal](Proofs/Grid/RSpacePathFinal.lean) and [PlainRun](Proofs/Grid/PlainRun.lean) apply to all five targets, with the separate unrestricted whole-figure case in the latter.

The converse [graph transducer](Proofs/Grid/ClosedGraphOutput.lean) starts with blank work tapes. It computes the number of records, emits the directory and repeats the ordered traversal to print the terms. The measuring tape is aligned before these passes. [ClosedGraphReduction](Proofs/Grid/ClosedGraphReduction.lean) identifies every output bit with the row reduction. The prefix bound counts allocated cells across all 96 binary work tapes. The number of tapes and the controller depend only on the source, independently of the input. [ClassificationHard](Proofs/Grid/ClassificationHard.lean) gives the bound as a fixed multiple of the input bit length's logarithmic width and requires a well-formed row on every input. For the P reduction, [ClosedCircuitOutput](Proofs/Grid/ClosedCircuitOutput.lean) implements the two passes for a polynomial-size circuit. The first pass collects the number of records. The second runs the same gate calculation with actual printing enabled. A single term stream gives the same answer for all five recognition targets. Flipping the polarity exchanges the two sign allowances. [ClassificationCircuit](Proofs/Grid/ClassificationCircuit.lean) and [ClassificationGates](Proofs/Grid/ClassificationGates.lean) connect the two streams to the completeness statements. [ClassificationFinal](Proofs/Grid/ClassificationFinal.lean) discharges the gate obligation for all inputs.

## Reading the final statements

The word model in Proposition 15 allows fixed-cost operations on a packed screen word. [TruthWords](Proofs/Grid/TruthWords.lean) interprets arbitrary table inputs as oracles on incidence words. A set of positive supports specifies the meaning of these queries. The implementation accesses the selected addresses on demand. The complete schedule includes a charge for the remaining interior addresses even if a discrepancy terminates comparison early. Arithmetic counts in Proposition 11 use the separate [finite difference model](ISOLATION.md).

The [binary DNF format](Proofs/Grid/BookTapeFormat.lean) lists the grid points in positive dimension and gives the terms by literal references. The [rectangle reader](Proofs/Grid/RectReaderFrame.lean) recovers the side lengths as coordinate maxima and checks that every cell occurs exactly once. The input caps count occurrences before simplification. Ill-formed strings are outside the language. The hard instances use one axis. A single machine and its constants are chosen before the input string. NP uses an accepting computation within a polynomial number of steps. For deterministic polynomial time an accepting state persists until the deadline. NL uses reachability in the bounded work region. The writers operate on actual strings and have separate polynomial-time or logarithmic-workspace specifications as required.

In Appendix E, input length includes the dimension header. The upper bound prints a cover of all positive rows and no negative rows, with a bound on the number of rules. The lower transfer applies to a row optimizer with the specified binary interface and gives an optimizer for Min-DNF with a relaxed exponent. The consequence for NP is conditional on the published implication, passed as a premise. No assumption about Min-DNF approximation is used for Proposition 17.
