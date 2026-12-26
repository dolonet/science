# Binary Template Searches on Finite Grids

The paper is by Dmitrii Gorev and Alexey Dolotov. From the directory containing [main.tex](../main.tex), run the following to build the paper and check the examples.

~~~sh
mkdir -p build
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -output-directory=build main.tex || exit 1
done
python3 -IB anc/run_checks.py
~~~

Both figures and the bibliography are in the TeX file. The PDF build requires pdfLaTeX with Latin Modern and TikZ. For formal verification follow the [Lean instructions](../../README.md#checking-the-proofs).

The Python checks require CPython 3.10 or later with the standard library and assertions enabled. Keep the directory containing these programs next to the file `main.tex` as in the source archive. No network connection is needed.

## Formal proofs

The [Lean 4 project](../../README.md) contains the proof sources, [statement index](../../STATEMENTS.md) and [kernel audit](../../audit/README.md). The [scope note](../../README.md#scope) describes the representations and cost models. The Python checks below run separately.

## Reproducing the results

From this directory run

~~~sh
python3 -IB run_checks.py
~~~

Each program runs in a fresh interpreter. The driver checks the exit status and compares the entire standard output, including intermediate lines, with the corresponding text file in `outputs/`. It reports a difference with line numbers. The 14 programs include finite checks for Appendices D and E. A full run takes about a minute on a typical desktop. To run individual checks, use

~~~sh
python3 -IB run_checks.py check_tables.py
python3 -IB run_checks.py check_grid.py
python3 -IB run_checks.py check_windows.py
python3 -IB run_checks.py check_extensions.py
~~~

The normal run leaves the reference files unchanged. To replace them after a deliberate update, run `python3 -IB run_checks.py --record`. This option requires a full run. It writes the results and timing log after all programs finish successfully.

## Coverage

| Program | Finite checks | Where to read |
|---|---|---|
| check_tables.py | The displayed inputs, answers and totals of Table 1, all twelve square percentages and the limits row of Table 2. It also checks the opening percentages, the six-cell example and the counts for a two-by-three grid directly in the TeX source. Missing source or inconsistent numbers cause a failure. | Tables 1–2, §§1–6 |
| check_windows.py | Truth tables of every search on all 63 nonempty subsets of a two-by-three rectangle and four further windows. The program groups searches by black figure, checks the count in each group and the strict bound for the movable sample, and compares the three samples. | §4, §5 |
| check_grid.py | Direct enumeration of 96,774 search descriptions on 15 grids. Each placement is isolated and each prescribed bit is flipped. The program checks uniqueness, representation by whole figures, counts conditional on accepting a movable figure, both formulas for the number of searches, and the numerical examples in the figures. It also compares exact DNF optima for 400 searches. | §§2–5, Appendices A and B |
| check_differences.py | In-place second differences against direct face sums on 176 grids and exact proportions for the three samples on binary cubes through dimension ten and squares with matching numbers of cells where possible. | §§5–6, Appendix C |
| check_extensions.py | Nonrectangular windows, strip counts, the decomposition of the error terms for the uniform bounds with constants 4 and 2, and the dual count. Additional experiments cover estimates on squares, cyclic shifts, unrestricted dictionary costs, the endpoint reduction in Proposition 17 and a preliminary test on uniformly sampled truth tables evaluated by exact averaging. | §§5–7, Appendix C |
| check_wide.py | Losses when a box is shortened on one or several axes, the count of full searches, the first corrections and the three leading terms in Corollary 14 on rectangles of fixed dimension. | §6, Appendix C |
| verify_table.py | A separate implementation using packed truth tables. It checks all truth tables on six small grids and recovers 4,118 descriptions on a row of seven cells. The one-bit perturbation test changes each answer of the **corner detector** on each of six specified grids with at least three cells. This test concerns that particular detector. | §2, Appendix A |
| check_dictionary_distance.py | Minimum disagreement with a dictionary of bounded size by exhaustive search on rows of one to four cells and the two-by-two square, including the three-cell search for `01`. | §§3 and 7.3 |
| check_axes.py | A bijection for shifts with a common transverse vector, missing faces, and a finite geometric sum. A further numerical check bounds the error on a square of side 32. | §§5–6, Appendix C |
| check_refinements.py | Prefix encoding and boundary estimates for 1,515 windows, opposite unit vectors and both examples on the line. Numerical comparisons for two families of boxes, directed graphs, monotone circuits and formulas with three variables. | Theorem 9, Corollary 14, Theorem 16 |
| check_invariance.py | Direct comparison of translation classes for 39,661 white searches across every nonempty subwindow of a three-by-three square. Checks disjointness and uniqueness. On 22 rectangles, checks the product description and divisor sum. Tests both conditional equivalents and the additive correction on two sequences of rectangles. | Lemma 6, Theorem 7, Sections 5 and 6 |
| check_shortest.py | Counts shortest DNFs by enumerating implicants and combining their truth tables for 23,316 black-only descriptions on rows and subwindows of a square. Compares every coefficient with the counts by oriented edges or labelled acyclic digraphs. | Theorem 18 |
| check_gap.py | All nonempty choices of allowed start counts on 996 windows and 489,496 window–function pairs. Nontrivial refined bounds on 81 larger windows in the interval-and-powers family. | Appendix D |
| check_candidates.py | For all 196,884 pairs of windows and truth tables on rows of lengths one to four, a two-by-two square and the set {0, 1, 3, 4}, checks that every admissible search is covered by a retained search with no false positives. Checks the full-search list separately. | Appendix E |

## Interpreting the checks

The numerical comparisons use integers and rational numbers. The square percentages in Table 2 are obtained by rounding the exact ratios to the displayed precision. Other decimals in the output illustrate the estimates on a finite sample of grids. The limits row is compared with the values stated in the paper. Its proof is asymptotic.

The 63 windows in check_windows.py include six singletons. The program checks that the movable sample is empty in each singleton and forms no conditional ratio there. Across the 63 windows the program enumerates 5,330 searches. The four additional windows are counted separately.

The 15 grids in check_grid.py include rows of lengths 1 through 9 and six further shapes. Some shapes agree after deleting unit axes. On those with at most four cells, the program compares the layer scans and depth-first recognition algorithm with exhaustive membership in three classes on all 196,884 truth tables. The classes are searches with specified shifts, full searches and full searches for rectangular patches. It records every probed index to detect a repeated read. This instrumentation uses extra memory. The Python implementation tests the answers and probe order only. The word-RAM cost is proved in Appendix A. The separate packed implementation in verify_table.py uses the enumeration routine in verify_positive.py.

For the separate width-three reduction used in the Lean formalization of Theorem 16, check_grid.py takes all 256 subsets of the eight signed three-variable clauses. It constructs the DNF, checks the width of every term and compares its output with the complement of the auxiliary CNF. It compares satisfiability with existence of a nonzero witness for the constructed formula, verifies the extreme inputs and checks the translated witness on 419,904 extended assignments in total. The same program checks the dual count and the strict bound for movable figures, where applicable, on all 1,364 ordered side-length tuples of dimensions one through five with entries from one through four.

For Proposition 17, check_extensions.py considers all 65,814 Boolean functions on zero to four interior cells. The count includes the two constants at each size. The program enumerates ordinary terms independently of the search rules. It keeps exactly the rules that imply both endpoint literals. Breadth-first search over unions of truth tables computes the minimum numbers of terms, full searches and searches with specified shifts. The three optima agree for each interior function. For rectangular patches on the extended row, the same search returns the number of accepting interior assignments. This last comparison concerns only the instances produced by the reduction.

The extra finite estimates for square grids in check_axes.py and check_extensions.py supplement the first corrections in Appendix C.3. The proofs in the paper do not depend on these computations. Finite tests cannot establish the running time, the asymptotic estimates or the complexity classification.

The program check_refinements.py uses the common reduction in Theorem 16. It checks all 4,096 loop-free directed graphs on four named vertices, 144 monotone circuit instances and their duals, and all 256 subsets of the eight signed three-variable clauses. The tests compare the source answers with acceptance of all nonempty words, and verify a translated witness whenever the answers differ from the OR function. The finite comparisons for Corollary 14 examine dimensions 3 to 10 and require relative errors below 0.001 for dimensions 9 and 10 only.

## Original-language titles

В. Н. Козлов. Распознавание изображений, представляемых конечным множеством точек. Фундаментальная и прикладная математика 15(5), 95–110 (2009). [Math-Net.Ru](https://www.mathnet.ru/rus/fpm1248).

## Thesis by A. A. Osmanzade

Османзаде Айтана Али гызы. Свойства булевых функций, представляющих изображения на ячеистом экране. Магистерская диссертация. Московский государственный университет имени М. В. Ломоносова, филиал МГУ в городе Баку, факультет прикладной математики. Баку, 2014.

Pages 5 to 7 introduce equivalence by translation on a square screen. Lemma 2 on pages 9 and 10 counts the placements of a nonempty figure.
