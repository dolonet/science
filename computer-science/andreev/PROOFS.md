# Supporting results

[Statement index](STATEMENTS.md) · [Checking the proofs](README.md#checking-the-proofs)

Each section links to the numbered theorem and a selection of its definitions and supporting lemmas. The selection highlights assumptions worth checking. The full proof term is available in Lean.

## Theorem 1

[Representation over a prescribed field](Statements/PaperRepresentation.lean#L60). One table with two disjoint lists per input supplies both directions of the bijection in time polynomial in the field order.

- [`Andreev.Bit.prescribed_time`](Proofs/Representation/PrescribedTime.lean#L27)
- [`Andreev.Bit.RepresentationTime.order`](Proofs/Representation/RepresentationOrder.lean#L28)
- [`Andreev.Network.prescribed_field`](Proofs/Representation/ReadableTable.lean#L22)
- [`Andreev.Network.johnson_interval`](Proofs/Representation/JohnsonField.lean#L10)
- [`Andreev.Routing.johnson_ceil`](Proofs/Representation/JohnsonCeil.lean#L6)

## Corollary 1

[Decision and counting](Statements/PaperDecision.lean#L13). Decision and parsimonious counting cover both field sequences, including the nonzero variant with zero in every list.

- [`Andreev.Bit.matrix_complete`](Proofs/Interpolation/TableCompleteness.lean#L21)
- [`Andreev.Bit.matrix_membership`](Proofs/Representation/MatrixMembership.lean#L42)
- [`Andreev.Bit.johnson_primes`](Proofs/Interpolation/TableCompleteness.lean#L35)
- [`Andreev.Bit.johnson_powers`](Proofs/Interpolation/TableCompleteness.lean#L40)

## Corollary 2

[VNP-completeness](Statements/PaperProjectionWindows.lean#L28). For both sequences, [completeness](Proofs/Projections/VNPWindow.lean#L13) uses nonuniform polynomially bounded projections over the given coefficient field. The cap need not be computable.

- [`Andreev.VNP.prime_scoped`](Proofs/Projections/ScopedVNP.lean#L33)
- [`Andreev.VNP.power_scoped`](Proofs/Projections/ScopedVNP.lean#L41)
- [`Andreev.Network.prime_NW_HC_range`](Proofs/Projections/ProjectionRange.lean#L35)
- [`Andreev.Network.ext_NW_HC_range`](Proofs/Projections/ProjectionRange.lean#L45)
- [`Andreev.Cost.nth_prime_log_bound`](Proofs/Supplement/PrimeGrowth.lean#L49)

## Lemma 1

[From circuits to colorings](Statements/PaperCircuits.lean#L9). A graph of linear size has one passing coloring per accepting input and recovers each bit from its designated edge.

- [`Andreev.Network.Native.graph_size`](Proofs/Representation/CircuitColor.lean#L14)
- [`Andreev.Network.Native.graphEquiv`](Proofs/Representation/CircuitColor.lean#L35)
- [`Andreev.Network.Native.graph_read`](Proofs/Representation/CircuitColor.lean#L40)
- [`Andreev.Bit.WordTime.circuitGraph`](Proofs/Representation/GenerateGraph.lean#L25)
- [`Andreev.Bit.WordTime.circuitColor`](Proofs/Representation/GenerateColor.lean#L14)

## Lemma 2

[One row per comparison](Statements/PaperComparisons.lean#L9). Distinct rows and disjoint outcome lists are chosen once and support every setting of the comparison tests.

- [`Andreev.Bit.GraphTime.allComparisons`](Proofs/Representation/ColorPresented.lean#L17)
- [`Andreev.Bit.GraphTable.forTests`](Proofs/Representation/WatchMenu.lean#L59)
- [`Andreev.Bit.GraphTable.menu_row`](Proofs/Representation/WatchMenu.lean#L28)
- [`Andreev.Bit.GraphTableTime.passToValues`](Proofs/Representation/WatchMaps.lean#L13)
- [`Andreev.Bit.GraphTableTime.valuesToPass`](Proofs/Representation/WatchMaps.lean#L21)
- [`Andreev.Bit.GraphTableTime.originalRows`](Proofs/Representation/WatchTests.lean#L16)
- [`Andreev.Bit.GraphTableTime.testMenu`](Proofs/Representation/WatchTests.lean#L40)
- [`Andreev.Bit.FieldTime.values_iff`](Proofs/Representation/AllValues.lean#L13)

## Lemma 3

[Short words](Statements/PaperPathsTheorems.lean#L58). For large q the algorithm chooses c and produces q distinct maps with words of logarithmic length.

- [`Andreev.Word.short_words`](Proofs/Representation/ShortWords.lean#L62)
- [`Andreev.Bit.FieldTime.shortFamily`](Proofs/Representation/TimedWords.lean#L60)

## Lemma 4

[A table of routes](Statements/PaperPathsTheorems.lean#L77). There are ⌈(q+1)/6⌉ addresses. For maximum word length L the bounds are 2L on length and 24q(L+1) on load.

- [`Andreev.Bit.FieldTime.exactRoutes`](Proofs/Representation/ExactTimed.lean#L26)

## Lemma 5

[Routing comparisons](Statements/PaperForests.lean#L28). For sufficiently large C and CN log₂ q ≤ √q, a connected loopless multigraph with at least one edge admits separate copy trees and comparison edges with pairwise disjoint endpoints. The placement avoids fixed points and both orbits of infinity.

- [`Andreev.Bit.GraphTime.routeForest`](Proofs/Representation/TreeRoutes.lean#L14)
- [`Andreev.Bit.GraphTime.trimForest`](Proofs/Representation/TreePlacement.lean#L28)
- [`Andreev.Routing.safe_routes`](Proofs/Representation/SafeRoutes.lean#L66)

## Lemma 6

[Raising the degree cap](Statements/PaperPadding.lean#L10). Distinct new zero rows raise the degree cap bijectively and retained lists scale by nonzero factors.

- [`Andreev.exists_padding`](Proofs/FieldTests/Andreev/Padding.lean#L100)
- [`Andreev.paddingEquiv`](Proofs/FieldTests/Andreev/Padding.lean#L90)

## Lemma 7

[Cubic fibers](Statements/PaperPowers.lean#L11). The irreducible fiber count holds in every finite extension and regular fibers are exactly the indicated orbits.

- [`Andreev.CubicFiber.exists_irreducible_cubics`](Proofs/FieldTests/CubicFiber.lean#L269)
- [`Andreev.CubicFiber.eval_Q_eq_zero_iff_orbit`](Proofs/FieldTests/CubicFiber.lean#L154)

## Lemma 8

[Power test](Statements/PaperPowers.lean#L23). The strict threshold counts nonzero powers and forces an exact polynomial power over the same field.

- [`Andreev.PowerTest.power_test`](Proofs/FieldTests/PowerTest.lean#L50)
- [`Andreev.PowerTest.power_of_many_values`](Proofs/FieldTests/PowerTest.lean#L17)

## Lemma 9

[Comparisons from a fixed product](Statements/PaperComparisons.lean#L14). In characteristic at least five the split and quadratic-extension constructions give the comparison table. The anchor fixes the global ordering of the two polynomial roots.

- [`Andreev.Bit.GraphTime.colorLarge`](Proofs/Representation/ColorLarge.lean#L18)
- [`Andreev.Bit.colorSquare`](Proofs/Representation/ColorSquare.lean#L9)
- [`Andreev.PowerTest.ordered_pair_of_local_tests`](Proofs/Representation/PowerRecovery.lean#L62)
- [`Andreev.Bit.GraphTable.forTests`](Proofs/Representation/WatchMenu.lean#L59)
- [`Andreev.Bit.GraphTableTime.passToValues`](Proofs/Representation/WatchMaps.lean#L13)
- [`Andreev.Bit.GraphTableTime.valuesToPass`](Proofs/Representation/WatchMaps.lean#L21)
- [`Andreev.SampleField.sample_normalized_discriminant_degree`](Proofs/Supplement/SampleDegree.lean#L28)

## Lemma 10

[Complete trace test](Statements/PaperTrace.lean#L11). Repeated roots are allowed. For each p and h ≥ 2 the general denominator bound is sharp as the denominator varies.

- [`Andreev.Trace.complete_test`](Proofs/FieldTests/CompleteTest.lean#L44)
- [`Andreev.Trace.delta_degree`](Proofs/FieldTests/CancelTop.lean#L30)
- [`Andreev.Trace.Sharp.first_excluded`](Proofs/FieldTests/SharpAll.lean#L15)
- [`Andreev.Trace.Sharp.every_degree`](Proofs/FieldTests/SharpAll.lean#L54)

## Lemma 11

[Linear encoding](Statements/PaperLinear.lean#L59). With positive readout width below the extension degree the same chosen rows support independent restrictions on the encoded entries.

- [`Andreev.Trace.linear_table`](Proofs/Representation/LinearTable.lean#L36)
- [`Andreev.Bit.FieldTime.wideTable`](Proofs/Representation/WideComplete.lean#L18)
- [`Andreev.Bit.WideTableTime.inverse`](Proofs/Representation/WideInverse.lean#L16)
- [`Andreev.Trace.Jump.restrict_fit`](Proofs/Representation/JumpRestrict.lean#L13)

## Lemma 12

[Three colors by linear tests](Statements/PaperComparisons.lean#L21). The statement allows h ≥ 2. At h = 2 the size hypothesis fails because the denominator bound is one.

- [`Andreev.Bit.GraphTime.generalLinear`](Proofs/Representation/ColorGeneral.lean#L28)
- [`Andreev.Bit.watch_range`](Proofs/Representation/WatchRange.lean#L5)
- [`Andreev.Bit.GraphTable.forTests`](Proofs/Representation/WatchMenu.lean#L59)
- [`Andreev.Bit.GraphTableTime.passToValues`](Proofs/Representation/WatchMaps.lean#L13)
- [`Andreev.Bit.GraphTableTime.valuesToPass`](Proofs/Representation/WatchMaps.lean#L21)

## Theorem 2

[Optimal field sizes](Statements/PaperUniversalSizes.lean#L45). Both universal lower bounds allow arbitrary data lists. The separate lower bound assumes bounded data width. The constructions use singleton data lists. The leading constants have the additional hypotheses recorded in [LogTable](Proofs/Supplement/LogTable.lean).

- [`Andreev.Cost.optimal_fields`](Proofs/Universal/OptimalFields.lean#L13)
- [`Andreev.Cost.shared_order`](Proofs/Universal/CommonCatalogue.lean#L10)
- [`Andreev.Cost.single_order`](Proofs/Universal/UpperCatalogue.lean#L13)
- [`Andreev.Cost.worst_case`](Proofs/Universal/CostWorst.lean#L9)
- [`Andreev.Cost.catalogue_lower`](Proofs/Universal/LowerCatalogue.lean#L9)
- [`Andreev.Cost.arbitrary_data_lower`](Proofs/Universal/FreeData.lean#L9)
- [`Andreev.Cost.flag_limit`](Proofs/Universal/FlagLimit.lean#L71)
- [`Andreev.Cost.singleton_eight`](Proofs/Supplement/LogTable.lean#L11)
- [`Andreev.Cost.data_eighteen`](Proofs/Supplement/LogTable.lean#L29)

## Theorem 3

[Fixed circuits and trace switches](Statements/PaperUniversalTrace.lean#L96). The constructions use powers of four. The converse uses covering switches and permits arbitrary data lists over any finite field. Universality and uniqueness force k < q.

- [`Andreev.Bit.Compact.trace_theorem`](Proofs/Universal/CompactConstruction.lean#L16)
- [`Andreev.Bit.Compact.Family.explicit`](Proofs/Universal/CompactExplicit.lean#L26)
- [`Andreev.Bit.separate_explicit`](Proofs/Universal/ExplicitSeparate.lean#L10)
- [`Andreev.Cost.trace_converse_of_unique`](Proofs/Universal/CapBelow.lean#L42)
- [`DG285.ProgramCost.affine_coset_bound`](Proofs/Reduction/ProgramCost.lean#L243)
- [`DG285.ProgramCost.affine_switch_bound`](Proofs/Reduction/ProgramCost.lean#L268)

## Theorem 4

[One table over a prescribed field](Statements/PaperUniversalPrescribed.lean#L106). One table over the prescribed field precedes the program and the explicit word algorithms handle construction and both maps.

- [`Andreev.Bit.Compact.prescribed_universal`](Proofs/Universal/CompactUniversal.lean#L11)
- [`Andreev.Bit.Compact.Family.overField`](Proofs/Universal/FamilyCompactPrescribed.lean#L60)
- [`Andreev.Bit.Compact.Family.interval`](Proofs/Universal/FamilyCompactPrescribed.lean#L68)
- [`Andreev.Bit.Compact.universal_matrix`](Proofs/Supplement/CompactMatrix.lean#L36)

## Lemma 13

[Two readings](Statements/PaperSitesResults.lean#L17). The timed construction tabulates invertible site readings and nonzero auxiliary tests for arbitrary reflection weights in every characteristic.

- [`Andreev.Two.two_readings`](Proofs/Projections/TwoReadings.lean#L41)
- [`Andreev.Two.matrixAct_reflection`](Proofs/Projections/MatrixInvolution.lean#L99)
- [`Andreev.Bit.QuadraticTime.twoReadings`](Proofs/Universal/TwoReadingsTime.lean#L37)

## Lemma 14

[Kernel of the trace checks](Statements/PaperTrace.lean#L33). In characteristic two, the external checks vanish precisely for the unique lift of a polynomial of degree below ℓ.

- [`DG29.TraceKernel.trace_kernel`](Proofs/FieldTests/TraceKernel.lean#L188)
- [`Andreev.Trace.complete_test`](Proofs/FieldTests/CompleteTest.lean#L44)

## Lemma 15

[Independent controls](Statements/PaperSitesResults.lean#L49). In characteristic two every first array and program has a unique polynomial with an invertible binary shift of the selected second coordinates.

- [`Andreev.Two.neighbor_controls`](Proofs/Projections/NeighborControls.lean#L24)
- [`Andreev.Two.Affine.affine_controls`](Proofs/Supplement/AffineControls.lean#L13)
- [`Andreev.Two.ControlData.fits`](Proofs/Projections/ControlData.lean#L55)
- [`Andreev.Two.ControlData.eq_answer`](Proofs/Projections/ControlData.lean#L58)
- [`Andreev.Bit.RowTime.independent`](Proofs/Universal/IndependentTime.lean#L26)
- [`DG29.TraceControls.independentControls`](Proofs/Projections/TraceControls.lean#L106)
- [`Andreev.Two.ControlData.root_samples_iff`](Proofs/Universal/ControlTail.lean#L17)
- [`Andreev.SixCheck.unitSwitch_full_code`](Proofs/Supplement/SixFull.lean#L85)

## Lemma 16

[Universal circuit](Statements/PaperUniversalCircuit.lean#L26). Compiled programs enforce zero padding. Every setting, including one the compiler never emits, admits a circuit of linear size.

- [`Andreev.Bit.Compact.router_circuit`](Proofs/Universal/RouterFamily.lean#L38)
- [`Andreev.Bit.Compact.family`](Proofs/Universal/CompactConstruction.lean#L10)
- [`Andreev.Bit.Compact.Family.realizes`](Proofs/Universal/FamilyCompactCompiler.lean#L65)
- [`Andreev.Bit.Compact.Family.fixed`](Proofs/Universal/FamilyCompactCompiler.lean#L77)
- [`Andreev.Bit.ToProgram.compactTime`](Proofs/Universal/FamilyCompactCompiler.lean#L55)
- [`Andreev.Bit.Compact.tap_count`](Proofs/Universal/CompactNumber.lean#L14)
- [`Andreev.Bit.Compact.prescribed_universal`](Proofs/Universal/CompactUniversal.lean#L11)

## Theorem 5

[Degree range for projections](Statements/PaperProjectionWindows.lean#L43). The window is required for every sufficiently large scale. Both indexings give circuit VNP completeness under nonuniform projections.

- [`Andreev.VNP.prime_complete`](Proofs/Projections/VNPWindow.lean#L33)
- [`Andreev.VNP.extension_complete`](Proofs/Projections/VNPWindow.lean#L60)
- [`Andreev.Network.window_indices`](Proofs/Projections/DegreeWindow.lean#L15)
- [`Andreev.Network.square_window`](Proofs/Projections/SquareWindow.lean#L6)
- [`Andreev.Network.real_window`](Proofs/Projections/RealWindow.lean#L6)

## Proposition 1

[A bound at each field size](Statements/PaperRangePointwise.lean#L10). Both bounds use one absolute constant. The algorithms receive the nonuniform choice of retained rows.

- [`Andreev.Bit.point_room`](Proofs/Interpolation/PointBound.lean#L9)
- [`Andreev.Bit.pointwise`](Proofs/Extensions/Pointwise.lean#L17)
- [`Andreev.Network.thin_rows`](Proofs/Reduction/ThinRows.lean#L8)

## Corollary 3

[Modular gates](Statements/PaperProjectionModular.lean#L17). For fixed depth and prime modulus the size bound is exponential in a positive power of q under the stated degree gap. The Lean proof uses majority as its hard function.

- [`Andreev.Modular.modular_bound`](Proofs/Projections/ModularBound.lean#L11)
- [`Andreev.Modular.xor_bound`](Proofs/Projections/ModularXor.lean#L9)

## Proposition 2

[Nonnegative projections](Statements/PaperProjectionNonnegative.lean#L11). The minimum common order has exponent 1/α. Both field sequences satisfy the spacing condition in the general theorem.

- [`Andreev.Cuts.nonnegative_cost`](Proofs/Projections/NonnegativeCost.lean#L11)
- [`Andreev.Cuts.nonnegative_primes`](Proofs/Projections/NonnegativeCost.lean#L36)
- [`Andreev.Cuts.nonnegative_powers`](Proofs/Projections/NonnegativeCost.lean#L42)
- [`Andreev.Cuts.cube_order`](Proofs/Projections/CubeOrder.lean#L9)

## Proposition 3

[A criterion for nonnegative projections](Statements/PaperProjectionNonnegative.lean#L60). The three conditions are equivalent for nonnegative real substitutions with polynomial bounds on the selected orders.

- [`Andreev.Cuts.projection_criterion`](Proofs/Projections/ProjectionCriterion.lean#L11)
- [`Andreev.Cuts.prime_criterion`](Proofs/Projections/ProjectionCriterion.lean#L21)
- [`Andreev.Cuts.power_criterion`](Proofs/Projections/ProjectionCriterion.lean#L26)
- [`Andreev.Cuts.cycle_ratio`](Proofs/Projections/CycleOrder.lean#L20)
- [`Andreev.Cuts.sparse_failure`](Proofs/Projections/SparseWindow.lean#L31)
- [`Andreev.Cuts.real_thresholds`](Proofs/Projections/RealThresholds.lean#L15)

## Proposition 4

[Direct cycle projections](Statements/PaperProjectionTours.lean#L17). The lower bound permits arbitrary scalars. The upper bound uses a power of four and only variables, zero and one.

- [`Andreev.Direct.minimum_exists`](Proofs/Projections/DirectCycles.lean#L20)
- [`Andreev.Direct.direct_cycles`](Proofs/Projections/DirectCycles.lean#L33)
- [`Andreev.Direct.direct_upper`](Proofs/Projections/DirectCycles.lean#L10)

## Theorem 6

[Deterministic extension of the degree range](Statements/PaperRangeDeterministic.lean#L17). Deterministic choice works in every characteristic under the stated square root gap condition.

- [`Andreev.Bit.high_theorem`](Proofs/Extensions/HighTheorem.lean#L9)
- [`Andreev.Bit.highMargin_cubic`](Proofs/Supplement/CubicMargin.lean#L19)

## Theorem 7

[A characteristic-dependent bound](Statements/PaperRangeDeterministic.lean#L56). The characteristic enters the improved margin for extension degree h ≥ 2.

- [`Andreev.Bit.characteristic_bound`](Proofs/Extensions/FixedTheorem.lean#L9)
- [`Andreev.Bit.fixed_even`](Proofs/Interpolation/FixedParity.lean#L5)
- [`Andreev.Bit.fixed_odd`](Proofs/Interpolation/FixedParity.lean#L20)
- [`Andreev.Bit.fixedMargin_cubic`](Proofs/Supplement/CubicMargin.lean#L35)

## Lemma 17

[Choosing sign rows](Statements/PaperSigns.lean#L62). One deterministically chosen row set detects both signs simultaneously for all eligible polynomials except scalar multiples of squares.

- [`Andreev.Signs.sign_rows`](Proofs/Interpolation/SignRows.lean#L18)
- [`Andreev.Bit.FieldTime.signRowsTime`](Proofs/Interpolation/SignTime.lean#L10)

## Corollary 4

[Decision and counting near interpolation](Statements/PaperInterpolation.lean#L11). Completeness applies to caps computable on the given powers. The explicit choice includes the binary case with a cube root gap.

- [`Andreev.Bit.near_powers_scoped`](Proofs/Interpolation/NearScoped.lean#L9)
- [`Andreev.Bit.binary_cube_complete`](Proofs/Interpolation/CubeComplete.lean#L14)
- [`Andreev.Bit.power_prescribed_plan`](Proofs/Supplement/PowerPrescribed.lean#L25)

## Lemma 18

[Two readings over a subfield](Statements/PaperRangePacket.lean#L106). A common set of addresses and a fixed plane work for every matrix. The algorithms use explicit field data.

- [`Andreev.Subfield.arbitrary_second`](Proofs/Extensions/SubfieldLemma.lean#L33)
- [`Andreev.Subfield.Setting.Correct`](Proofs/Extensions/SubfieldLemma.lean#L14)
- [`Andreev.Bit.PacketRequest.arbitrary_second`](Proofs/Extensions/PacketCost.lean#L12)
- [`Andreev.Subfield.Extension.response_zero`](Proofs/Universal/ResponseZero.lean#L11)
- [`Andreev.Subfield.Extension.response_rank`](Proofs/Universal/ResponseRank.lean#L13)

## Corollary 5

[Deterministic tables over nonprime fields](Statements/PaperRangeNonprime.lean#L9). The fifth root improvement has an extra restriction at extension degree three. The two table types have different size parameters.

- [`Andreev.Bit.nonprime_theorem`](Proofs/Extensions/NonprimeTheorem.lean#L11)
- [`Andreev.Nonprime.Margin`](Proofs/Extensions/LiftMargin.lean#L7)
- [`Andreev.MatrixGate.output_labels`](Proofs/Supplement/InputOutputLabels.lean#L11)

## Theorem 8

[A grid of lines](Statements/PaperRangeGrid.lean#L44). Given the circuit, P, k and the polynomial basis presentation, the algorithms construct the grid with singleton labels and compute both maps. The two specified orders keep the full intermediate grid.

- [`Andreev.Bit.grid_theorem`](Proofs/Extensions/GridTheorem.lean#L13)
- [`Andreev.Lines.grid_field`](Proofs/Extensions/GridField.lean#L11)
- [`Andreev.Bit.GridInput.cost`](Proofs/Extensions/GridCost.lean#L11)
- [`Andreev.Lines.exact_grid_consequences`](Proofs/Supplement/GridExactPower.lean#L67)
- [`Andreev.Bit.FullInput.full_cost`](Proofs/Supplement/GridOrders.lean#L57)
