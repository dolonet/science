import Grid

/-! Selected statements in the order of the manuscript. -/

-- Theorem 1. Recovery
#check Grid.theorem1_weights
#check Grid.theorem1_lower
#check Grid.theorem1_upper
#check Grid.absent_layer
#check Grid.theorem1_size
#check Grid.theorem1_recovery

-- Lemma 2. Placement isolation
#check Grid.Isolation.isolation
#check Grid.Isolation.Witness.restrict
#check Grid.Isolation.integer_isolation

-- Corollary 3. Essential variables and DNF minima
#check Grid.Isolation.essential_iff
#check Grid.Isolation.cellBounds
#check Grid.Isolation.placementDNF
#check Grid.Isolation.placementCost
#check Grid.Isolation.dnf_bounds
#check Grid.Isolation.dnf_unique
#check Grid.Isolation.uniquePrime

-- Theorem 4. Representation and failure certificates
#check Grid.dictionary_invariant
#check Grid.theorem4
#check Grid.theorem4_layer
#check Grid.theorem4_rectangle
#check Grid.cardinal_test
#check Grid.failure_certificate
#check Grid.first_missing
#check Grid.CertificateBits.address_size
#check Grid.CertificateBits.certificate
#check Grid.Criterion.measured
#check Grid.Criterion.shift_check
#check Grid.Criterion.address_bound
#check Grid.Criterion.checked
#check Grid.Criterion.check_bound

-- Proposition 5. Whole figures
#check Grid.proposition5
#check Grid.Classes.minimum_lower
#check Grid.Classes.minimum_attained
#check Grid.Classes.minimum_unique

-- Lemma 6 and Theorem 7. White templates
#check Grid.White.lattice
#check Grid.White.product_stable
#check Grid.White.theorem7

-- Theorem 8. Probability on arbitrary windows
#check Grid.theorem8
#check Grid.movable_probability
#check Grid.theorem8_boundary
#check Grid.boundary_box
#check Grid.Estimates.group_probability
#check Grid.two_start_equality
#check Grid.Estimates.shared_numerator
#check Grid.Estimates.sample_positive
#check Grid.Estimates.one_cell

-- Section 5.1. Enumeration on arbitrary windows
#check Grid.window_count_figures
#check Grid.window_count_search
#check Grid.window_count_full
#check Grid.window_count_good

-- Theorem 9. Prefix bound, loss tail and both bounds on the total count
#check Grid.lossWindow_prefix
#check Grid.lossWindow_tail
#check Grid.lossWindow_searches_lower
#check Grid.lossWindow_searches_upper
#check Grid.lossWindow_probability
#check Grid.OverlapBound.finite_bounds
#check Grid.lossWindow_lattice_probability
#check Grid.lossWindow_lattice_sequence
#check Grid.lossWindow_lattice_relative_limit
#check Grid.LossWindowLine.lower_sharpness
#check Grid.LossWindowLine.lower_sharpness_invariance
#check Grid.SharpLine.quadratic_sharp
#check Grid.invariant_search_count
#check Grid.lossWhite_lattice_probability
#check Grid.lossWhite_lattice_equiv

-- Theorem 10. Rectangles and the intersections
#check Grid.theorem10_figures
#check Grid.theorem10_patches
#check Grid.theorem10_full
#check Grid.theorem10_searches
#check Grid.theorem10_dual
#check Grid.theorem10_good
#check Grid.White.rectangular_white_count
#check Grid.Classes.universal_dictionaries
#check Grid.Classes.card_representable_patches
#check Grid.Classes.figure_intersections
#check Grid.Classes.card_figure_searches
#check Grid.Classes.rectangle_good
#check Grid.Inclusion.lower_counts

-- Proposition 11. Finite differences
#check Grid.Differences.proposition11
#check Grid.Differences.proposition11_black
#check Grid.Differences.integer_black
#check Grid.Differences.execute_spec
#check Grid.Differences.proposition11_counts
#check Grid.Differences.arithmetic_bound
#check Grid.Differences.slots_bound
#check Grid.Differences.bits
#check Grid.Differences.five_accumulators

-- Theorem 12. Uniform estimates
#check Grid.theorem12
#check Grid.Estimates.sharp_patch_card
#check Grid.Longitudinal.sharp_search_card
#check Grid.Longitudinal.theorem12_actual
#check Grid.Estimates.patch_remainder_lower
#check Grid.Estimates.search_remainder_lower
#check Grid.Estimates.strip_actual
#check Grid.Estimates.information_limit
#check Grid.Estimates.growing_counts
#check Grid.Estimates.movable_equivalent
#check Grid.Longitudinal.spread_iff
#check Grid.Longitudinal.concrete_errors

-- Corollary 13. First corrections
#check Grid.corollary13
#check Grid.Estimates.corollary13_actual

-- Corollary 14. Three samples
#check Grid.corollary14
#check Grid.Rectangles.samples
#check Grid.Rectangles.conditional
#check Grid.Rectangles.multiple_limit
#check Grid.Estimates.rectangular_samples
#check Grid.Estimates.square_sharp
#check Grid.Estimates.binary_samples
#check Grid.Cube.partial_fraction
#check Grid.Cube.unbounded_factor
#check Grid.Square.failure
#check Grid.Square.among_good
#check Grid.Cube.rate

-- Corollary 14. Varying dimension, including invariant white searches
#check Grid.Estimates.GrowingRectangles.corollary14_masses
#check Grid.Estimates.TallRectangles.dictionary_movable
#check Grid.Estimates.TallRectangles.dictionary_multiple
#check Grid.Estimates.TallRectangles.invariant_movable
#check Grid.Estimates.TallRectangles.invariant_multiple
#check Grid.Cube.cube_dictionary_movable
#check Grid.Cube.cube_dictionary_multiple
#check Grid.Cube.cube_invariant_movable
#check Grid.Cube.cube_invariant_multiple

-- Corollary 14. Restoring unit axes
#check Grid.UniformTransport.mass_eq
#check Grid.UniformTransport.fraction_eq
#check Grid.UniformTransport.corollary14_eventual
#check Grid.UniformTransport.PaddedRectangles.tall_conditional
#check Grid.UniformTransport.cube_conditional_along

-- Proposition 15. Truth tables
#check Grid.ShiftList.Store.uninitialized
#check Grid.Recognition.DFS.proposition15_scan
#check Grid.Recognition.DFS.checked_work
#check Grid.Recognition.DFS.setup_and_scans
#check Grid.Recognition.exact_probe
#check Grid.Recognition.sharp_grid
#check Grid.Recognition.Setup.proposition15_metered

-- Theorem 16. DNF input
#check Grid.Recognition.screen_DNF
#check Grid.Succinct.verifyDNF_correct
#check Grid.Succinct.figureDict_test
#check Grid.Succinct.Solver.decide_sat
#check Grid.Succinct.Solver.polynomial
#check Grid.Succinct.search_bound
#check Grid.Succinct.dictionary_bound
#check Grid.SuccinctCost.figure_raw
#check Grid.SuccinctCost.dictionary_raw
#check Grid.SuccinctCost.search_raw
#check Grid.Complexity.Row.finite_search_unsat
#check Grid.Complexity.Row.finite_figureDict_unsat
#check Grid.Routing.uniform14
#check Grid.Routing.gadget_runtime
#check Grid.Routing.theorem16_hardness

-- Theorem 16. Signed reductions on rows
#check Grid.Complexity.Guard.output_eq
#check Grid.Complexity.Guard.reachability
#check Grid.Complexity.Guard.circuit_value
#check Grid.Complexity.Guard.signed_unsat

-- Theorem 16. Tests, bounded paths and streaming row maps
#check Grid.SignedMono.one_sign_search
#check Grid.SignedMono.one_sign_invariance
#check Grid.SignedMono.one_sign_dictionary
#check Grid.Implication.unsat_walks
#check Grid.SignedHorn.signed_work_bound
#check Grid.SignedHorn.comparison_work
#check Grid.SignedHorn.translation_work
#check Grid.Signed.search_check
#check Grid.Signed.closed_check
#check Grid.Signed.dictionary_check
#check Grid.Complexity.Stream.space_time
#check Grid.Complexity.Stream.graph_reduction
#check Grid.Complexity.Stream.circuit_reduction
#check Grid.Complexity.Stream.unsat_reduction

-- Theorem 16. Compact programs for the upper tests
#check Grid.Scan.whole_figure
#check Grid.Scan.one_sign
#check Grid.Scan.mixed
#check Grid.Scan.resource_bounds

-- Theorem 16. Raw lists and bounded choices
#check Grid.Scan.figure_list
#check Grid.Scan.one_sign_list
#check Grid.Scan.mixed_list
#check Grid.Scan.horn_result
#check Grid.Scan.path_check
#check Grid.Scan.IndexedWalkChecks.accepts_of_scans
#check Grid.Scan.walk_state_bits
#check Grid.ScanDigits.compareInput_correct
#check Grid.ScanDigits.workspaceBits_bound
#check Grid.ScanDigits.screen_comparison

-- Theorem 16. Configuration graph and deterministic tableau circuit
#check Grid.LogGraph.list_input_reduction
#check Grid.LogGraph.records_resource
#check Grid.LogGraph.pair_count_bound
#check Grid.LogGraph.exact_stack_bits
#check Grid.TimeCircuit.polynomial_decider_reduction
#check Grid.TimeCircuit.address_registers_bound
#check Grid.TimeCircuit.emitted_record_budget

-- Theorem 16. Finite-word frames, addressed scans and control
#check Grid.Scan.indexed_spec
#check Grid.Scan.frame_layout
#check Grid.Scan.frame_inj
#check Grid.Physical.plan_cost
#check Grid.Physical.reference_bounds
#check Grid.Physical.test_hit
#check Grid.Physical.compile_read
#check Grid.Physical.figure
#check Grid.Physical.monochrome
#check Grid.Physical.path_spec
#check Grid.Physical.ticket_spec
#check Grid.Physical.path_bound
#check Grid.Physical.per_visit
#check Grid.Physical.mixed

-- Proposition 17. Minimum number of searches
#check Grid.Complexity.Row.finite_grid_reduction
#check Grid.Complexity.proposition17_reduction
#check Grid.Complexity.proposition17_patch
#check Grid.Verifier.rectangular_verifier
#check Grid.Verifier.projected
#check Grid.Routing.uniform15
#check Grid.Routing.guard_runtime
#check Grid.Routing.proposition17_hardness
#check Grid.Verifier.Loop.indexed_cost
#check Grid.Verifier.Loop.indexed_correct
#check Grid.Verifier.Loop.program_size

-- Both reductions. Layout, execution and composition
#check Grid.Routing.safe_addresses
#check Grid.Routing.values
#check Grid.Routing.append_polynomial
#check Grid.Routing.chain_transfer

-- Appendix B, Section 7.3 and Section 5.2. Shortest DNFs, dictionary error, rows and membership patterns
#check Grid.Isolation.nonunique_iff
#check Grid.Approximation.greedy
#check Grid.Approximation.unrestrictedBound
#check Grid.Approximation.unrestrictedAttained
#check Grid.Row.figures_count
#check Grid.Row.dictionaries_count
#check Grid.Row.patches_count
#check Grid.Row.empty_pattern
#check Grid.Row.full_count
#check Grid.Row.search_count
#check Grid.Row.search_step
#check Grid.Row.good_count
#check Grid.Row.figure_search_count
#check Grid.Classes.Family.exhaustive
#check Grid.Classes.Family.rowCounts
#check Grid.Classes.strict

-- Illustrations and finite numerical results
#check Grid.Examples.figure1
#check Grid.Examples.figure2
#check Grid.Examples.histogram
#check Grid.Examples.ring_collision
#check Grid.Examples.prime01
#check Grid.Examples.table1
#check Grid.Percentages.actual
#check Grid.Percentages.squareSide3
#check Grid.Percentages.squareSide4
#check Grid.Percentages.squareSide8
#check Grid.Percentages.squareSide16
#check Grid.SmallNumbers.twoByThreeCounts
#check Grid.SmallNumbers.threeCellCounts
#check Grid.SmallNumbers.samples_23
#check Grid.Estimates.row_constants
#check Grid.Estimates.width_two

-- Source reductions for Theorem 16 and Proposition 17
#check Grid.Complexity.CookTableau.bounded_history_iff
#check Grid.Complexity.CookTableau.tableau_iff
#check Grid.Complexity.CookTableau.reduction_clause_bound
#check Grid.Complexity.CookTableau.reduction_variable_bound
#check Grid.Complexity.CookTableau.reduceBounded_correct
#check Grid.Complexity.CookTableau.cookLevin_of_polynomial_time
#check Grid.ThreeMatching.labelled_reduction
#check Grid.ThreeMatching.tripartite_reduction
#check Grid.Tripartite.generated_correct
#check Grid.Tripartite.generated_row_search
#check Grid.ThreeMatching.generated_row_search_reduction
#check Grid.ThreeMatching.generated_row_bounds
#check Grid.Complexity.Targets.table_read
#check Grid.Complexity.Targets.two_targets

-- Proposition 17. Explicit token and table formats
#check Grid.Complexity.CookTableau.emit_correct
#check Grid.Complexity.CookTableau.scanOutput_value
#check Grid.Complexity.CookTableau.scanOutput_visits
#check Grid.MatchCost.printed_exact
#check Grid.MatchCost.serialized_time_bound
#check Grid.MatchCost.binary_literal_width
#check Grid.Pipeline.receive
#check Grid.Pipeline.transmit_length
#check Grid.Pipeline.parsed_sat
#check Grid.Pipeline.machine_to_table

-- Proposition 17. From the machine to a decoded row and budget
#check Grid.Pipeline.printed_roundtrip
#check Grid.Pipeline.output_table
#check Grid.Pipeline.scanPipeline_decoded
#check Grid.Pipeline.scanPipeline_yes
#check Grid.Pipeline.scanPipeline_visits

-- Theorem 16 and Proposition 17. Binary interfaces and local choices
#check Grid.BookTape.bookTape_bound
#check Grid.BookTape.book_tape_movements
#check Grid.BookTape.book_ref
#check Grid.BookTape.compareBookInput_screen
#check Grid.BookTape.pack_work_words
#check Grid.Physical.indexed_paths
#check Grid.Physical.horn_spec
#check Grid.Physical.program_spec
#check Grid.Physical.charge
#check Grid.Physical.signed_upper
#check Grid.Physical.listed_upper
#check Grid.Physical.Flow.bounds
#check Grid.Physical.pathBlock_exact
#check Grid.Physical.letters_spec
#check Grid.Physical.deterministic_scan
#check Grid.Complexity.Stream.decodeStream_spec
#check Grid.TimeCircuit.binary_recognition
#check Grid.TimeCircuit.workspace_logarithmic
#check Grid.LogGraph.Tape.binary_with_resources
#check Grid.LogGraph.Tape.logarithmic_workspace
#check Grid.Pipeline.Binary.primitives_bounded
#check Grid.Pipeline.Binary.compileMatchingInput_visits
#check Grid.Pipeline.Binary.compileTable_cost
#check Grid.Pipeline.Binary.signedStream_visits
#check Grid.Pipeline.Binary.source_two_binary_targets
#check Grid.BudgetVerify.runRect_exact
#check Grid.BudgetVerify.runRect_time
#check Grid.BudgetVerify.runRect_reject
#check Grid.BudgetVerify.runRow_exact
#check Grid.BudgetVerify.runRow_time
#check Grid.BudgetVerify.runRow_reject
#check Grid.BudgetVerify.pipeline_runRow

-- Theorem 16 and Proposition 17. Compiled decisions and binary reductions
#check Grid.Physical.Wire.answer_eq
#check Grid.Physical.Wire.horn_eq
#check Grid.Physical.Wire.sweep_eq
#check Grid.Physical.Wire.choice_read
#check Grid.Physical.Wire.runBits_eq
#check Grid.Physical.Wire.input_spec
#check Grid.Physical.Wire.targets
#check Grid.Physical.Dispatch.machine
#check Grid.Physical.Dispatch.pack_spec
#check Grid.Physical.Dispatch.pack_injective
#check Grid.Physical.Dispatch.compile_eval
#check Grid.Physical.Dispatch.compile_height
#check Grid.Physical.Dispatch.dispatch
#check Grid.Physical.Dispatch.classification
#check Grid.RowTransfer.transfer
#check Grid.RowTransfer.recording
#check Grid.RowTransfer.agreed
#check Grid.RowTransfer.graph_widths
#check Grid.RowTransfer.circuit_widths
#check Grid.RowTransfer.formula_widths
#check Grid.RowTransfer.raw_syntax
#check Grid.RowTransfer.raw_transfer
#check Grid.CircuitRun.writeBinary_correct
#check Grid.CircuitRun.produce_decode
#check Grid.CircuitRun.ripple_live
#check Grid.CircuitRun.occupied_during_expression
#check Grid.CircuitRun.tickFrame_exact
#check Grid.CircuitRun.storage_logarithmic
#check Grid.CircuitRun.binary_register_reduction
#check Grid.CircuitRun.produced_length_bound
#check Grid.LogGraph.Run.run_value
#check Grid.LogGraph.Run.simultaneous
#check Grid.LogGraph.Run.run_reduction
#check Grid.Pipeline.Binary.runSignedPackedSource_recognition
#check Grid.Pipeline.Binary.runSignedPackedSource_polynomial
#check Grid.Pipeline.Binary.compileBitMatching_verified
#check Grid.Pipeline.Binary.compileBitMatching_cost

-- Theorem 16, Proposition 17 and Appendix E. Program costs and bit interfaces
#check Grid.Physical.Dispatch.withTimers
#check Grid.Physical.Dispatch.testRow_spec
#check Grid.Physical.Dispatch.entries_spec
#check Grid.Physical.Fetch.reload_spec
#check Grid.Physical.Fetch.advance_spec
#check Grid.Physical.Fetch.gen_code
#check Grid.Physical.Fetch.outer_charge
#check Grid.Physical.Fetch.perform_spec
#check Grid.Physical.Fetch.request_spec
#check Grid.Physical.Fetch.reachable
#check Grid.Physical.Fetch.registers
#check Grid.Physical.Fetch.read_header
#check Grid.Physical.Fetch.measure_bound
#check Grid.Physical.Fetch.pad
#check Grid.Physical.Fetch.cost_uniform
#check Grid.Physical.Fetch.vector_space
#check Grid.Physical.Fetch.recognition
#check Grid.RowBridge.bookBits_spec
#check Grid.RowBridge.live_adapter
#check Grid.RowBridge.graph_framed_length
#check Grid.RowBridge.circuit_framed_length
#check Grid.RowBridge.graph_resident_with_adapter
#check Grid.RowBridge.circuit_resident_with_adapter
#check Grid.RegLocal.seek_moves
#check Grid.RegLocal.graph_division_during_ripple
#check Grid.RegLocal.circuit_sections_during_ripple
#check Grid.RegLocal.graphBook_value
#check Grid.RegLocal.circuitBook_value
#check Grid.RegLocal.afterOutput_exact
#check Grid.DirectoryReduction.from_graph
#check Grid.DirectoryReduction.from_circuit
#check Grid.DirectoryReduction.signed_directory
#check Grid.BudgetRun.matchingSource_to_budget
#check Grid.BudgetRun.compileBudgetRows_verified
#check Grid.BudgetRun.bitMatchingSource_polynomial
#check Grid.ApproxRun.readTemplates_written
#check Grid.ApproxRun.serialize_placed
#check Grid.ApproxRun.guard_count
#check Grid.ApproxRun.computedCatalogue_exact
#check Grid.ApproxRun.executable_transfer
#check Grid.ApproxRun.conditional_lower_bound

-- Recognition on bits, fixed programs, source languages and greedy approximation.
#check Grid.Physical.Direct.step_map
#check Grid.Physical.Direct.gen_code
#check Grid.Physical.Direct.localCall_suffix
#check Grid.Physical.Direct.localCall_read_bound
#check Grid.Physical.Direct.state_eq
#check Grid.Physical.Direct.execute_eq
#check Grid.Physical.Direct.safe_spec
#check Grid.Physical.Direct.checkBits_eq
#check Grid.Physical.Direct.upper
#check Grid.Physical.Direct.row
#check Grid.Physical.Direct.graph
#check Grid.Physical.Direct.circuit
#check Grid.Physical.Live.live_turn_meters
#check Grid.Physical.Live.requestWithHead_exact
#check Grid.Physical.Live.traceAt_roundtrip
#check Grid.Physical.Live.scalar_reservation
#check Grid.Physical.Live.cost_uniform
#check Grid.Physical.Live.recognition
#check Grid.Languages.budget_membership
#check Grid.Languages.budget_hard
#check Grid.Languages.row_format
#check Grid.Languages.framed_hard
#check Grid.Languages.nl_hard
#check Grid.Languages.p_hard
#check Grid.Languages.conp_hard
#check Grid.GreedyRun.schedule_bound
#check Grid.GreedyRun.rectangular_approximation
#check Grid.Physical.Static.member_eq
#check Grid.Physical.Static.visitM_eq
#check Grid.Physical.Static.pick_eq
#check Grid.Physical.Static.build_eq
#check Grid.Physical.Static.program_eq
#check Grid.Physical.Static.local_eq

-- Static programs on arbitrary bit inputs, complete frames and positive dimension.
#check Grid.Physical.Live.probe_cost
#check Grid.Physical.Live.probe_counter_words
#check Grid.Physical.Live.probe_distance_logarithmic
#check Grid.Physical.Live.probe_recognition
#check Grid.Physical.Static.Run.step_exact
#check Grid.Physical.Static.Run.fromSub_exact
#check Grid.Physical.Static.Run.locate_names
#check Grid.Physical.Static.Run.locationFrame_log
#check Grid.Physical.Static.Run.controller_traffic
#check Grid.Physical.Static.localRun_eq
#check Grid.Physical.Static.main_eq
#check Grid.Physical.Static.checked_eq
#check Grid.Physical.Static.exec
#check Grid.Physical.Static.figure_exec
#check Grid.Physical.Static.both_locations
#check Grid.Physical.Static.inner_compare
#check Grid.RectReader.exact_port
#check Grid.RectReader.checkRecognition_reject
#check Grid.RectReader.checkRecognition_eq
#check Grid.RectReader.read_frames
#check Grid.Recognize.decide_all
#check Grid.Recognize.upper
#check Grid.Recognize.graph_reduction
#check Grid.Recognize.circuit_reduction
#check Grid.Recognize.negative_reduction
#check Grid.Languages.positive_membership
#check Grid.Languages.positive_hard
#check Grid.Languages.optimize_exact
#check Grid.GreedyRun.checker_printed
#check Grid.GreedyRun.printed_against_budget
#check Grid.GreedyRun.guardMachine_table
#check Grid.GreedyRun.ordinaryOptimizer_transfer
#check Grid.GreedyRun.scanKhotSaket_of_lowering

-- Nested recognition, finite certificate program and positive optimizer arity.
#check Grid.GuardRun.readScan_value
#check Grid.GuardRun.execution
#check Grid.GuardRun.execution_frame
#check Grid.Physical.Static.Run.traffic_bits
#check Grid.Physical.Static.Charge.true_input
#check Grid.Physical.Static.Charge.job_eq
#check Grid.Physical.Static.Charge.job_cost
#check Grid.Physical.Static.Charge.sufficient
#check Grid.Physical.Static.Charge.service_bound
#check Grid.Physical.Static.Charge.prefix_eq
#check Grid.Physical.Static.Charge.compute_bound
#check Grid.Physical.Static.Charge.polynomial
#check Grid.Physical.Static.Charge.read_valid
#check Grid.Physical.Static.Charge.fields_pack
#check Grid.Physical.Static.Charge.stack_reservation
#check Grid.Physical.Static.Charge.simultaneous_bound
#check Grid.Physical.Static.Charge.scalar_log
#check Grid.Physical.Static.Binary.decoded
#check Grid.Physical.Static.Binary.run_eq
#check Grid.Physical.Static.Binary.run_bound
#check Grid.Physical.Static.Binary.limit_poly
#check Grid.Physical.Static.Binary.recognition
#check Grid.Physical.Static.Binary.figure
#check Grid.FiniteProgram.Code.exec_value
#check Grid.FiniteProgram.loop_frame
#check Grid.FiniteProgram.Code.runs
#check Grid.FiniteProgram.Realized.polynomial
#check Grid.FiniteProgram.Realized.rangeLen
#check Grid.FiniteProgram.Realized.eqBits
#check Grid.FixedCheck.check_code
#check Grid.FixedCheck.axis_value
#check Grid.FixedCheck.slot_value
#check Grid.FixedCheck.rule_eq
#check Grid.FixedCheck.hit_eq
#check Grid.FixedCheck.body_eq
#check Grid.FixedCheck.check_eq
#check Grid.FixedCheck.parsed_membership
#check Grid.FixedCheck.certifies
#check Grid.Physical.Static.Memory.binary_checkpoints
#check Grid.Physical.Static.Memory.absolute_head_fits
#check Grid.Physical.Static.Memory.guard_query_budget
#check Grid.Physical.Static.Memory.plain_log

-- Ordinary transfer, two-pass writers and finite bit-string programs.
#check Grid.GreedyRun.Physical.physical_bound
#check Grid.GreedyRun.Physical.lowered_exact
#check Grid.GreedyRun.ordinaryOptimizer_clocked
#check Grid.GreedyRun.ordinaryKhotSaket_clocked
#check Grid.GreedyRun.TemplateWitness.best_exists
#check Grid.GreedyRun.TemplateWitness.optimal_response
#check Grid.GreedyRun.FullRows.witness_feasible
#check Grid.GreedyRun.FullRows.example_machine
#check Grid.GreedyRun.FullRows.example_parse
#check Grid.GreedyRun.FullRows.example_nonoptimal
#check Grid.WriterRun.Graph.execute_value
#check Grid.WriterRun.Circuit.execute_value
#check Grid.WriterRun.Graph.bits_value
#check Grid.WriterRun.Circuit.bits_value
#check Grid.WriterRun.Graph.execution
#check Grid.WriterRun.Circuit.execution
#check Grid.WriterRun.nl_scoped
#check Grid.WriterRun.p_scoped
#check Grid.FiniteProgram.Realized.bind
#check Grid.FiniteProgram.Bounded.of_le
#check Grid.FixedCheck.program_code
#check Grid.FixedParse.splitField_eq
#check Grid.FixedParse.sides_eq
#check Grid.FixedParse.check_eq
#check Grid.FixedParse.reader_code
#check Grid.FixedParse.finite_verifier
#check Grid.FixedParse.pipeline_finite
#check Grid.FixedDecisions.certificate
#check Grid.FixedGreedy.print_code
#check Grid.FixedGreedy.selected_eq
#check Grid.FixedGreedy.split_records
#check Grid.FixedGreedy.seed_exists
#check Grid.FixedGreedy.covers_all
#check Grid.FixedGreedy.eligible
#check Grid.FixedGreedy.solution_result
#check Grid.FixedGreedy.print_correct
#check Grid.FixedGreedy.solve_result
#check Grid.FixedDecisions.greedy
#check Grid.FixedCook.paint_tableau
#check Grid.FixedCook.triples_exact
#check Grid.FixedCook.compiler
#check Grid.FixedCook.source_code
#check Grid.FixedBudget.print_code
#check Grid.FixedBudget.print_matcher
#check Grid.FixedBudget.print_verified
#check Grid.FixedBudget.print_polynomial
#check Grid.FixedMatching.ids_eq
#check Grid.FixedMatching.engine_code
#check Grid.FixedMatching.engine_exact
#check Grid.FixedMatching.small_code
#check Grid.FixedMatching.framed_code
#check Grid.FixedMatching.bit_program
#check Grid.FixedMatching.reduction
#check Grid.FixedMatching.proposition17

-- Clocked bit machines, signed reduction and bounded work tapes.
#check Grid.FixedRuntime.reference_eq
#check Grid.FixedRuntime.decode_eq
#check Grid.FixedCook.source_bound
#check Grid.FixedSigned.print_code
#check Grid.FixedSigned.send_exact
#check Grid.FixedSigned.fileOf_code
#check Grid.FixedSigned.negative
#check Grid.FiniteProgram.Code.toCore
#check Grid.FiniteProgram.Realized.toCore
#check Grid.FiniteProgram.Core.toRealized
#check Grid.FiniteAdder.add_run
#check Grid.FiniteAdder.sub_run
#check Grid.FiniteAdder.le_run
#check Grid.FiniteLower.ofBits_encode
#check Grid.FiniteLower.lower_length
#check Grid.FiniteLower.upper_length
#check Grid.FiniteLower.visit_run
#check Grid.FiniteLower.Implementation.fold
#check Grid.FiniteLower.compile
#check Grid.FiniteLower.implement
#check Grid.FiniteLower.Port.capture_run
#check Grid.FiniteLower.Port.capture_tree
#check Grid.FiniteLower.Port.write_run
#check Grid.FiniteLower.Port.single_run
#check Grid.FiniteLower.Port.ordinary
#check Grid.FiniteLower.Port.pair_size
#check Grid.FiniteLower.Port.pair_inverse
#check Grid.FiniteLower.Port.readPair_exact
#check Grid.FiniteLower.Port.paired_bound
#check Grid.FiniteLower.Port.bit_machine
#check Grid.FiniteLower.Port.witness_machine
#check Grid.FiniteLower.Port.proposition17
#check Grid.FiniteLower.Port.greedy
#check Grid.FiniteLower.Port.coNP_hard
#check Grid.Closed.Code.Eval.run_compiled
#check Grid.Closed.Code.finite_stepState
#check Grid.Closed.Code.finite_path
#check Grid.Closed.Graph.finite_space
#check Grid.Closed.Circuit.finite_space
#check Grid.Closed.Register.times_changes
#check Grid.Closed.Register.Division.quotient_changes
#check Grid.Closed.Register.Exponent.exponent_changes
#check Grid.Closed.Macro.bootstrap_digits
#check Grid.Closed.Macro.copyShort_eval
#check Grid.Closed.Graph.header_fits
#check Grid.Closed.Circuit.header_fits
#check Grid.Closed.Graph.decode_changes
#check Grid.Closed.Print.header_changes

-- Single-tape complexity, register programs and the graph test.
#check Grid.Register.RGuard.valid_eq
#check Grid.Register.RGuard.fields
#check Grid.Register.entries_code
#check Grid.Register.plain_eq
#check Grid.Register.local_test
#check Grid.Register.scan_eq
#check Grid.Register.path_calls
#check Grid.Register.script
#check Grid.Register.finite
#check Grid.Register.recognition
#check Grid.Register.figure
#check Grid.Register.RFinite.procedure
#check Grid.Register.RFinite.lower
#check Grid.RClass.guarded_spec
#check Grid.RClass.wire_limit_le
#check Grid.RClass.budget_limit_le
#check Grid.RClass.registerVerifier_exact
#check Grid.RClass.signed_inP
#check Grid.RClass.signed_inCoNP
#check Grid.RClass.widthThree
#check Grid.RClass.arbitraryWidth
#check Grid.RClass.positive_budget
#check Grid.RClass.proposition17
#check Grid.SingleBlock.prepare_run
#check Grid.SingleBlock.compiled
#check Grid.SingleBlock.exact_tape_trace
#check Grid.SingleBlock.compiled_tape
#check Grid.SingleTape.accepts_iff
#check Grid.SingleTape.System.accepts_eq
#check Grid.SingleTape.System.input_eq
#check Grid.SingleTape.System.stutters
#check Grid.SingleTape.physical_word
#check Grid.SingleTape.Follows.invert
#check Grid.SingleTape.prefix_run
#check Grid.SingleTape.rewind
#check Grid.SingleTape.finish_guess
#check Grid.SingleTape.nd_start
#check Grid.SingleTape.stored_loaded
#check Grid.SingleTape.follows_steps
#check Grid.SingleTape.failure
#check Grid.SingleTape.compiler
#check Grid.SingleTape.polynomial
#check Grid.SingleTape.decision
#check Grid.SingleTape.witness
#check Grid.SingleTape.proposition17
#check Grid.SingleTape.oneSided
#check Grid.SingleTape.negative
#check Grid.Closed.Graph.labelled_decode_changes
#check Grid.Closed.Graph.input_changes
#check Grid.Closed.Graph.transition_changes
#check Grid.Closed.Graph.choices_meaning
#check Grid.Closed.Graph.local_pair_changes
#check Grid.Closed.Graph.check_changes
#check Grid.Closed.Graph.startLabel_spec
#check Grid.Closed.Graph.mainBounds
#check Grid.Closed.Graph.blank_repeat_changes
#check Grid.Closed.Graph.setupLength_eval

-- Logarithmic-space programs, graph reduction and exact gap examples.
#check Grid.White.Examples.sample_counts
#check Grid.White.Examples.consecutive
#check Grid.White.Examples.separated
#check Grid.LBank.input_spec
#check Grid.LBank.peek_spec
#check Grid.LBank.loop_trace
#check Grid.LBank.compiler
#check Grid.LBank.boot
#check Grid.Register.RSpace.run_exact
#check Grid.Register.RSpace.measured_bounds
#check Grid.Register.RSpace.takePacket_exact
#check Grid.Register.RSpace.procedure_drop
#check Grid.Register.RSpace.PacketSlots.readPacket_exact
#check Grid.Register.RSpace.PacketSlots.physical_packet
#check Grid.Register.RSpace.Choice.sticky_end
#check Grid.Register.RSpace.Choice.guided_replay
#check Grid.Register.RSpace.Choice.reconstruct
#check Grid.Register.RSpace.Choice.fromTotal
#check Grid.LPath.sweep_trace
#check Grid.LPath.prepares
#check Grid.LPath.finishes
#check Grid.LPath.countdown_exact
#check Grid.LPath.advance_exact
#check Grid.LPath.paths
#check Grid.LPath.on_bank
#check Grid.LPath.total
#check Grid.TrackGraph.exact
#check Grid.TrackGraph.inNL
#check Grid.TrackGraph.machine_deterministic
#check Grid.PlainRun.Halts.all_prefixes
#check Grid.PlainRun.workBits_log
#check Grid.PlainRun.scalar
#check Grid.PlainRun.signs
#check Grid.PlainRun.figure
#check Grid.LPath.upper_closed
#check Grid.Closed.Graph.setup_eval
#check Grid.Closed.Graph.deliver_changes
#check Grid.Closed.Graph.publish_header_changes
#check Grid.Closed.Graph.graphReplay_eq
#check Grid.Closed.Graph.replay_changes
#check Grid.Closed.Graph.wire_eval
#check Grid.Closed.Graph.wire_finite
#check Grid.Closed.Graph.graphWire_spec
#check Grid.Closed.Graph.nl_finite_reduction
#check Grid.Classification.graph
#check Grid.Classification.three
#check Grid.Classification.both

-- Theorem 16, word addresses and exact examples.
#check Grid.White.face_padding
#check Grid.White.cube_white_count
#check Grid.White.row_white_count
#check Grid.Examples.same_layers
#check Grid.Examples.missing_box
#check Grid.Examples.missing_start
#check Grid.Examples.parity
#check Grid.Examples.parity_stable
#check Grid.Examples.endpoints
#check Grid.proposition5_arbitrary
#check Grid.Examples.two_minima
#check Grid.Examples.near_square
#check Grid.Recognition.RandomAccess.exact_table
#check Grid.Recognition.RandomAccess.admissible
#check Grid.Recognition.RandomAccess.proposition15
#check Grid.Classification.pair
#check Grid.Classification.horn
#check Grid.Classification.assemble
#check Grid.Classification.signed_program
#check Grid.Classification.circuit_of_prints
#check Grid.Classification.tape_writer
#check Grid.Classification.classification_of_gates
#check Grid.Closed.Circuit.setup_eval
#check Grid.Closed.Circuit.body_gate_eval
#check Grid.Closed.Circuit.dispatch_gate_eval
#check Grid.Closed.Circuit.wire_gate_cases
#check Grid.Closed.Circuit.wire_eval_from_gate_cases
#check Grid.Closed.Circuit.wireOutput_spec
#check Grid.Closed.Circuit.finite_from_gate_cases
#check Grid.Closed.Circuit.output_polynomial
#check Grid.Closed.Circuit.output_row
#check Grid.Closed.Circuit.wire_finite
#check Grid.Classification.theorem16

-- Theorem 18. Counts of shortest DNFs
#check Grid.Isolation.Shortest.theorem18
#check Grid.Isolation.Shortest.singleton_DNF_image
#check Grid.Isolation.Shortest.singleton_white_DNF_image

-- Appendix D.1. Gap in conditional probabilities
#check Grid.White.half
#check Grid.White.samples
#check Grid.White.probability_gap

-- Appendix D.2. Deletion and weighted counting
#check Grid.OverlapBound.popular
#check Grid.OverlapBound.weighted

-- Appendix E. Greedy upper bound and transfer of approximation factors
#check Grid.GreedyCover.executable_candidates_lt
#check Grid.GreedyCover.executable_plan_empty
#check Grid.GreedyCover.executable_approximation
#check Grid.GreedyCover.executable_row_visits
#check Grid.GreedyCover.preparation_polynomial
#check Grid.Complexity.Row.transfer_output
#check Grid.Complexity.Row.all_arities_transfer

-- Appendix E. Returning the actual rule descriptions
#check Grid.GreedyCover.serialized_evaluation
#check Grid.GreedyCover.serialized_approximation
#check Grid.GreedyCover.serialization_polynomial

-- Appendix E. Reducing the candidate list without changing the optimum
#check Grid.GreedyCover.placedColourings_card
#check Grid.GreedyCover.prunedDescriptions_card_le
#check Grid.GreedyCover.prunedTables_card_le
#check Grid.GreedyCover.prunedTables_subset_eligible
#check Grid.GreedyCover.eligible_dominated
#check Grid.GreedyCover.exactCover_prune
#check Grid.GreedyCover.pruned_budget_iff
#check Grid.GreedyCover.pruned_optimum_exists
