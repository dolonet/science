# Programmable Polynomial Graphs

*NP-Completeness of Andreev’s Problem and VNP-Completeness of the Full-Length Nisan–Wigderson Family*

**Alexey Dolotov and Dmitrii Gorev** · [PDF](paper/andreev.pdf) · [TeX](paper/main.tex) · [arXiv](https://arxiv.org/abs/2612.29353) · [Statement index](STATEMENTS.md) · [Verification](#checking-the-proofs)

Given a list of allowed values at each point of a finite field, does a polynomial of bounded degree meet every list? In Andreev’s problem the input is the full table of allowed pairs. A circuit can be encoded in this table so that **each accepting input gives exactly one fitting polynomial**.

The [statement index](STATEMENTS.md) links to 35 Lean theorems, including the results on [universal tables](Statements/PaperUniversalSizes.lean#L45) and [VNP-completeness of the full-length Nisan–Wigderson family](Statements/PaperProjectionWindows.lean#L28). The supplement to [arXiv v1](https://arxiv.org/abs/2612.29353v1) contains an earlier, partial formalization. The [numbering guide](STATEMENTS.md#reading-alongside-arxiv-v1) explains how to read the two side by side.

## Following the reduction

Start with [`Andreev.Paper.endToEnd`](Statements/MainTheorems.lean#L39). At the strict Johnson cutoff it proves NP-completeness and parsimonious #P-completeness over prime fields and over powers of each fixed prime. The proof uses the same table constructor throughout.

1. [`Represents`](Statements/PaperRepresentation.lean#L19) specifies the two disjoint lists at each data row. A fitting polynomial reads back one bit per row. The constraints on all rows together give uniqueness. [Theorem 1](Statements/PaperRepresentation.lean#L60) gives the construction, including the size and degree conditions.
2. [`compile`](Statements/PaperReduction.lean#L42) identifies the output matrix and gives a bijection from accepted witnesses to eligible polynomials. In the nonzero variant, the [new verifier](Proofs/Representation/OffsetSpec.lean#L8) accepts each original witness with a leading 1 and one extra all-zero word. Translating by the polynomial for that word makes zero fit every row. Excluding zero removes exactly the extra solution.
3. [`Compiled.reduces`](Statements/PaperReduction.lean#L33) carries the bijection through binary encoding. The [verifier](Proofs/Representation/WitnessClasses.lean#L17) uses a fixed polynomial number of choice bits. The [completeness definitions](Proofs/Reduction/CompleteClasses.lean#L8) specify the decision and counting reductions.

For a small example, take affine polynomials over the field of order 17. Requiring each of $f(0)$ and $f(1)$ to be 0 or 1 leaves four polynomials. The [lists at rows 2, 3 and 4](Proofs/Supplement/ListExample.lean#L18) read their values as `000`, `011`, `101` and `110`, exactly the triples satisfying $z=x\oplus y$. Each bit value has two symbols. Lean [checks the bijection](Proofs/Supplement/ListExample.lean#L173) and [rules out a single symbol per bit on this table](Proofs/Supplement/ListExample.lean#L185).

## Building the paper

The [PDF](paper/andreev.pdf) and the [statement index](STATEMENTS.md) use the same numbering. All figures and references are in [main.tex](paper/main.tex). From the repository root, run

~~~sh
cd computer-science/andreev/paper
mkdir -p build
pdflatex -output-directory=build main.tex
~~~

Repeat the last command until the cross-references settle. The result is `build/main.pdf`.

## Checking the proofs

From the repository root, with Git and [elan](https://github.com/leanprover/elan) available, run

~~~sh
cd computer-science/andreev
lake exe cache get
lake build
~~~

The [toolchain](lean-toolchain) selects Lean 4.8.0. The [manifest](lake-manifest.json) pins mathlib and its dependencies. The default build checks the numbered statements and their imports. Run `lake build ListExample` for the example above. To inspect the combined theorem, open [MainTheorems.lean](Statements/MainTheorems.lean#L39) in a Lean editor.

For the full [audit](audit/README.md), run the following in the same directory with Python 3.10 or later. Once the dependencies are available, this command works offline and can be run instead of `lake build`.

~~~sh
python3 check.py --jobs 3
~~~

The audit rebuilds the project in a fresh directory, checks the index against Lean and replays the proofs. The final replay starts with no imports at trust level zero. Checking that the formal definitions express the intended mathematics still requires reading them.
