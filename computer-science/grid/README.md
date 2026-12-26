# Binary Template Searches on Finite Grids

**Dmitrii Gorev and Alexey Dolotov** · [PDF](paper/grid.pdf) · [TeX](paper/main.tex) · [Finite checks](paper/anc/README.md) · [Statement index](STATEMENTS.md) · [Proof guide](PROOFS.md) · [Verification](#checking-the-proofs)

A template specifies black and white cells and leaves the remaining cells free. An image is accepted if it matches the template at one of the allowed positions. Which images determine the template and its positions?

The two extreme layers suffice. The lightest accepted images give all translates of the prescribed black cells. The heaviest images give the corresponding white cells. [Theorem 1](Proofs/Grid/Recovery.lean#L133) shows how to align the two lists, including the case in which one colour is absent.

## Reading the proofs

1. Start with the [six-cell example](Proofs/Grid/IsolationExamples.lean#L138) in Figure 2. The two lists have three entries each. The paper recovers all three placements from the 22 accepted words.
2. [Lemma 2](Proofs/Grid/IsolationVectors.lean#L28) isolates a chosen placement by fixing the cells outside its mask. This gives both [DNF lower bounds](Proofs/Grid/IsolationDNF.lean#L197).
3. [Theorem 4](Proofs/Grid/Dictionary.lean#L117) tests when a search rejects the empty image and is invariant under every translation that keeps the black figure in the window. The [estimates guide](ESTIMATES.md) explains why the probability of this event changes with the choice of sample.

The [statement index](STATEMENTS.md) links each of the 18 numbered results to the formal statements. [MainTheorems.lean](Statements/MainTheorems.lean) groups 761 selected declarations by topic, including supporting results. Their [types](audit/result-types.txt) can be read without installing Lean.

Start with [Theorem 16](Proofs/Grid/ClassificationFinal.lean) and [Proposition 17](Proofs/Grid/SingleTargets.lean) for the complexity classification. Both upper bounds and reductions use the [machine definitions](Proofs/Grid/LanguageClock.lean). The proof constructs the reductions directly from those machines. Separate block-program transfers assume hardness of their source problems. The direct proofs do not use those assumptions. See the [proof guide](PROOFS.md#interpreting-complexity-statements) for how to read the models and the [statement index](STATEMENTS.md) for all 18 results.

## Building the paper

The source includes both figures and the bibliography. From the repository root, with pdfLaTeX, Latin Modern and TikZ installed, run

~~~sh
cd computer-science/grid/paper
mkdir -p build
pdflatex -no-shell-escape -halt-on-error -output-directory=build main.tex
pdflatex -no-shell-escape -halt-on-error -output-directory=build main.tex
pdflatex -no-shell-escape -halt-on-error -output-directory=build main.tex
python3 -IB anc/run_checks.py
~~~

Compare the page count, extracted text, figures and tables in `build/main.pdf` with the supplied [PDF](paper/grid.pdf). PDF timestamps and TeX installations can differ. The 14 Python programs check finite instances, including the table values and the candidate reduction in Appendix E. See the [program guide](paper/anc/README.md).

## Checking the proofs

From `computer-science/grid`, with Git and [elan](https://github.com/leanprover/elan) installed, run

~~~sh
lake exe cache get
lake build
~~~

The cache command needs a network connection. For offline use with Lean and prebuilt dependencies, see the [`--packages` option](audit/README.md). The [toolchain](lean-toolchain) selects Lean 4.8.0. The [manifest](lake-manifest.json) pins mathlib and its dependencies. The default target checks the library and the 761 selected statements.

For a fresh build and [kernel replay](audit/README.md), run the following in the same directory with Python 3.10 or later. Once the dependencies are available, this command works offline and can replace `lake build`.

~~~sh
python3 -IB check.py --jobs 3
~~~

## Scope

The [statement index](STATEMENTS.md) uses the numbering of the article. The formal counting functions `figures`, `patches`, `fullSearches`, `searches` and `good` correspond to $c_X,p_X,f_X,s_X,g_X$.

The proofs cover recovery, isolation, the dictionary and single-figure criteria, the movable-figure inequality, enumeration, asymptotic estimates, recognition and minimization.

* Theorem 12 includes the strict bound with constant 4 on both actual remainders. See `Grid.Longitudinal.theorem12_actual`. Bounds for the first corrections are stated with explicit thresholds. Corollary 14 includes varying dimension, the restoration of unit axes and both conditional samples for dictionaries and invariance.
* Theorem 16 covers all five targets, the full width and sign classification, and unrestricted single-figure recognition. [Raw files](Proofs/Grid/RecognizeTargets.lean) allow repeated literal references and contradictions. [PlainRun](Proofs/Grid/PlainRun.lean) and [RSpacePathFinal](Proofs/Grid/RSpacePathFinal.lean) use deterministic and nondeterministic logspace. The [classification](Proofs/Grid/ClassificationTheorem.lean) includes the row requirement on every reduction and a separate bound on the width of its output.
* Proposition 17 has [certificate checkers](Proofs/Grid/BudgetVerifyComplete.lean) for explicit rectangles and compact rows. The [single-tape statements](Proofs/Grid/SingleTargets.lean) use the same definitions of NP, coNP and P for membership and for the sources of reductions. The [clocked bit-machine results](Proofs/Grid/PortFinal.lean) include the verifier, one-axis hardness, the greedy approximation and the polynomial reduction for the coNP cases. The [end-to-end budget result](Proofs/Grid/FixedMatchingResult.lean) pairs a finite certificate program with a finite reducer from each polynomially bounded nondeterministic source machine. The [fixed program](Proofs/Grid/FixedCheckVerifier.lean) uses only a finite collection of operations on lists and binary numbers after parsing. The checkers validate the input shape and consume the generated budget and table in the row case.
* Theorem 18 counts the shortest DNFs as sets of terms, including the refinement by literal count.
* Theorem 9 includes convergence in variable dimension and the two sharpness examples. The white-template classification and divisor sum, the overlap refinement and Appendix D are also formalized.
* Appendix E includes the greedy approximation, a polynomial visit bound and the transfer of approximation factors. [PrunedCandidates](Proofs/Grid/PrunedCandidates.lean) proves that at most $3^n-1$ candidates suffice and that the same budgets suffice for agreement on every row. Rules may overlap on positive rows. The executable greedy algorithm and its running-time proof use full enumeration. The external inapproximability theorem remains an input. The transfer constructs a single clocked optimizer for Min-DNF.

The [source manifest](audit/sources.sha256) identifies the files in the accompanying audit. Verifying hashes checks file identity only. A fresh kernel replay requires the build described above.

## Reproducing the results

The manuscript links to a [fixed copy of the proof library](https://github.com/dolonet/science/tree/72970fdd0c44f80ad41a96a35499a0712e39ef97/computer-science/grid). Compare the SHA-256 digests below with your local copies.

| File | SHA-256 |
| --- | --- |
| [TeX](paper/main.tex) | `841e6cad72fb2423e67e2fae5e40ade7d17f722b6fa789080ceeba73444d6637` |
| [Lean sources](audit/sources.sha256) | `561bd5649db7cd3239372f74b87d3760c41f83b7318919412868f862f03b77f8` |
| [Selected statements](audit/result-types.txt) | `d8b6aff2280edc94c3c37ecab91b5278876e6f8d0fc188bad95bdb1177a0c749` |
