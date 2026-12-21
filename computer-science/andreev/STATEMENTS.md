# Statement index

[Build and check the proofs](README.md#checking-the-proofs) · [All statements in Lean](Statements/MainTheorems.lean#L75) · [Supporting results](PROOFS.md)

The **Lean** column links to statements and proofs in the namespace `Andreev.Paper`. The titles link to selected definitions and intermediate results.

For the decision and counting results, [`endToEnd`](Statements/MainTheorems.lean#L39) combines Theorem 1 with [`compile`](Statements/PaperReduction.lean#L42) and [`Compiled.reduces`](Statements/PaperReduction.lean#L33). The same construction supplies the matrix and the bijection on witnesses.

## Circuits, comparisons and trace tests

Lean | Statement and scope
--- | ---
[`theorem1`](Statements/PaperRepresentation.lean#L60) | [Theorem 1 · Representation over a prescribed field](PROOFS.md#theorem-1). One fit per accepting input over any finite field in the stated size and degree range. For a presented field, three machines build the table and compute both maps.
[`corollary1`](Statements/PaperDecision.lean#L13) | [Corollary 1 · Decision and counting](PROOFS.md#corollary-1). Both modes on primes and on powers of a fixed prime. The cap algorithm and its eventual bounds need only hold on the chosen sequence.
[`corollary2`](Statements/PaperProjectionWindows.lean#L28) | [Corollary 2 · VNP-completeness](PROOFS.md#corollary-2). Over every coefficient field. Use successive primes from 3, or for each $t\ge 3$ the least power of a fixed prime at least $t$. The cap is below $q$ at every indexed order and between the Johnson cutoff and $q/3$ inclusive at all sufficiently large indexed orders.
[`lemma1`](Statements/PaperCircuits.lean#L9) | [Lemma 1 · From circuits to colorings](PROOFS.md#lemma-1). A connected, loopless graph of linear size, free data edges, exact readout and both timed maps.
[`lemma2`](Statements/PaperComparisons.lean#L9) | [Lemma 2 · One row per comparison](PROOFS.md#lemma-2). A numbered graph gives one table before the edge tests are chosen. Selection and both maps use that same table.
[`lemma3`](Statements/PaperPathsTheorems.lean#L58) | [Lemma 3 · Short words](PROOFS.md#lemma-3). At least $2^{20}$ field elements suffice. The algorithm writes $q$ words in $A,D$ with distinct actions.
[`lemma4`](Statements/PaperPathsTheorems.lean#L77) | [Lemma 4 · A table of routes](PROOFS.md#lemma-4). The selected set and all ordered routes are output together. Length and load use the actual longest word.
[`lemma5`](Statements/PaperForests.lean#L28) | [Lemma 5 · Routing comparisons](PROOFS.md#lemma-5). The algorithm writes disjoint copy trees, separate comparison endpoints and the retained addresses.
[`lemma6`](Statements/PaperPadding.lean#L10) | [Lemma 6 · Raising the degree cap](PROOFS.md#lemma-6). One choice of padding rows works for all lists and preserves membership in every label class.
[`lemma7`](Statements/PaperPowers.lean#L11) | [Lemma 7 · Cubic fibers](PROOFS.md#lemma-7). The bound counts irreducible cubics over every finite extension, including the original field.
[`lemma8`](Statements/PaperPowers.lean#L23) | [Lemma 8 · Power test](PROOFS.md#lemma-8). The strict upper bound counts nonzero power values, unless the polynomial itself is a power.
[`lemma9`](Statements/PaperComparisons.lean#L14) | [Lemma 9 · Comparisons from a fixed product](PROOFS.md#lemma-9). The comparison construction in characteristic at least five, with the same guarantees for every selection of tests.
[`lemma10`](Statements/PaperTrace.lean#L11) | [Lemma 10 · Complete trace test](PROOFS.md#lemma-10). The trace equivalence, uniqueness and degree formula include repeated roots. A counterexample exists at every larger denominator degree.
[`lemma11`](Statements/PaperLinear.lean#L59) | [Lemma 11 · Linear encoding](PROOFS.md#lemma-11). For nonempty $T$, one encoding gives the original lists, readout, both maps and a machine applying any later $m p^u$-bit mask.
[`lemma12`](Statements/PaperComparisons.lean#L21) | [Lemma 12 · Three colors by linear tests](PROOFS.md#lemma-12). The linear construction respects all three bounds, including the characteristic-dependent gap below interpolation.

## Shared tables and programming

Lean | Statement and scope
--- | ---
[`theorem2`](Statements/PaperUniversalSizes.lean#L45) | [Theorem 2 · Optimal field sizes](PROOFS.md#theorem-2). At the strict Johnson cutoff, all three optimal orders, including both universal lower bounds with unrestricted data lists. The separate lower bound tracks the data width.
[`theorem3`](Statements/PaperUniversalTrace.lean#L96) | [Theorem 3 · Fixed circuits and trace switches](PROOFS.md#theorem-3). The separate and universal constructions use fields of order $4^m$. The converse applies to any field when the switch lists cover it.
[`theorem4`](Statements/PaperUniversalPrescribed.lean#L106) | [Theorem 4 · One table over a prescribed field](PROOFS.md#theorem-4). One construction supports programming, the common matrix, the chosen lists and both maps over a given field.
[`lemma13`](Statements/PaperSitesResults.lean#L17) | [Lemma 13 · Two readings](PROOFS.md#lemma-13). Numbered arithmetic, an embedding, sites, reflections and weights give all reading and test tables. Empty site sets are included.
[`lemma14`](Statements/PaperTrace.lean#L33) | [Lemma 14 · Kernel of the trace checks](PROOFS.md#lemma-14). The external checks vanish precisely for a unique lift, including the zero polynomial.
[`lemma15`](Statements/PaperSitesResults.lean#L49) | [Lemma 15 · Independent controls](PROOFS.md#lemma-15). From numbered arithmetic, a row system, a binary basis and selected bits, compute the checks, switches and invertible shift.
[`lemma16`](Statements/PaperUniversalCircuit.lean#L26) | [Lemma 16 · Universal circuit](PROOFS.md#lemma-16). The compiler counts program positions and enforces padding. Every setting has a small circuit, even outside the image of the compiler.

## Projections and modular gates

Lean | Statement and scope
--- | ---
[`theorem5`](Statements/PaperProjectionWindows.lean#L43) | [Theorem 5 · Degree range for projections](PROOFS.md#theorem-5). For either indexing, an admissible order in every sufficiently large window gives VNP-completeness.
[`proposition1`](Statements/PaperRangePointwise.lean#L10) | [Proposition 1 · A bound at each field size](PROOFS.md#proposition-1). The retained addresses may be chosen nonuniformly. Given them, the algorithms work at the specified field size.
[`corollary3`](Statements/PaperProjectionModular.lean#L17) | [Corollary 3 · Modular gates](PROOFS.md#corollary-3). The modular-gate lower bound and both XOR cases. See the [proof comparison](#scope-of-verification).
[`proposition2`](Statements/PaperProjectionNonnegative.lean#L11) | [Proposition 2 · Nonnegative projections](PROOFS.md#proposition-2). For either indexing, the reciprocal gap exponent determines the growth of the least common order for nonnegative projections.
[`proposition3`](Statements/PaperProjectionNonnegative.lean#L60) | [Proposition 3 · A criterion for nonnegative projections](PROOFS.md#proposition-3). Three equivalent conditions connect the order windows, weighted verifier projections and cycle projections.
[`proposition4`](Statements/PaperProjectionTours.lean#L17) | [Proposition 4 · Direct cycle projections](PROOFS.md#proposition-4). The minimum allows arbitrary scalars. A power of four attains the upper estimate using variables, zero and one.

## Further degree ranges and subfields

Lean | Statement and scope
--- | ---
[`theorem6`](Statements/PaperRangeDeterministic.lean#L17) | [Theorem 6 · Deterministic extension of the degree range](PROOFS.md#theorem-6). The deterministic construction uses the smaller of the degree cap and the gap divided by the square root of the order.
[`theorem7`](Statements/PaperRangeDeterministic.lean#L56) | [Theorem 7 · A characteristic-dependent bound](PROOFS.md#theorem-7). The characteristic-dependent construction uses all three bounds for extension degree at least two.
[`lemma17`](Statements/PaperSigns.lean#L62) | [Lemma 17 · Choosing sign rows](PROOFS.md#lemma-17). One set works for all eligible polynomials over an odd-order field. The algorithm needs only a field presentation and a degree.
[`corollary4`](Statements/PaperInterpolation.lean#L11) | [Corollary 4 · Decision and counting near interpolation](PROOFS.md#corollary-4). The cap algorithm need only work on the chosen powers. The binary cube-root gap is an explicit instance.
[`lemma18`](Statements/PaperRangePacket.lean#L106) | [Lemma 18 · Two readings over a subfield](PROOFS.md#lemma-18). With numbered fields and an embedding, the addresses and coordinate plane are fixed before the matrix. The algorithms use the same readings.
[`corollary5`](Statements/PaperRangeNonprime.lean#L9) | [Corollary 5 · Deterministic tables over nonprime fields](PROOFS.md#corollary-5). The fifth-root improvement affects the second minimum only, under the stated condition on the extension degree or scale.
[`theorem8`](Statements/PaperRangeGrid.lean#L44) | [Theorem 8 · A grid of lines](PROOFS.md#theorem-8). A polynomial basis suffices for the grid, both maps and one symbol per bit value at each data row.

## Reading alongside arXiv v1

[arXiv v1](https://arxiv.org/abs/2612.29353v1) has 33 numbered results. This index has 35. Lemmas 1–9 keep their numbers. Lemmas 10–16 in v1 are Lemmas 11–17 here. The complete trace test (Lemma 10) and the two readings over a subfield (Lemma 18) have their own statements here.

Theorems, corollaries and propositions retain their numbers. Some statements have changed. Theorem 2 allows arbitrary data lists in both universal lower bounds. Theorem 8 covers the grid of lines, one of the two grids in v1.

## Scope of verification

Lean checks the formal statements and their proofs. The correspondence with the paper requires reading the mathematical definitions. For example, the proof of Corollary 3 [reduces strict majority to the table problem](Proofs/Projections/GateMajority.lean) before applying a lower bound. The proof in the paper uses a different hard function.

The [audit](audit/README.md) compares the elaborated types and selected proof dependencies of all 35 statements and the three connecting theorems. It also checks the locations of the supporting results.
