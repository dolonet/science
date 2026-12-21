# Verifying the proofs

Run these commands from [the project directory](../README.md#checking-the-proofs). The first checks the inventories and theorem links with Python alone. The second runs the full audit, including those checks.

~~~sh
python3 check.py --index-only
python3 check.py --jobs 3
~~~

The full run was tested on Linux. It needs Git, Python 3.10 or later, the pinned Lean compiler on `PATH` and compiled dependencies from `lake exe cache get`. Pass `--packages /path/to/packages` to use an existing Lake packages directory. The checker uses the Python standard library. Each worker runs Lean with two threads. The run takes tens of minutes on a multicore Linux machine.

The checker prints the path of a fresh work directory and leaves the logs there. A successful run ends with

~~~text
PASS: 2198 modules, 5179 declarations, 2069 negative controls, 35 numbered results and 3 connecting theorems.
~~~

## What to inspect

| File in the work directory | What it records |
| --- | --- |
| `Statements.txt` | Types, source positions and axiom reports for the [indexed results](../STATEMENTS.md), plus the types and positions of the [supporting declarations](../PROOFS.md). |
| `audited.txt` | All names checked with `#print axioms`. They include definitions and intermediate lemmas. |
| `rejections.txt` | The first error for each deliberately changed proof. The corresponding `Wrong*.lean` and `Wrong*.log` files give the full context. |
| `ReplayCheck.log` | Kernel replay of project theorems against the pinned libraries, including the number of skipped partial or unsafe support declarations. |
| `FromEmpty.log` | Reconstruction of the indexed results and the declarations they depend on, including library proofs. |

The largest source file, [SixCertificate.lean](../Proofs/Supplement/SixCertificate.lean), contains a certificate for a binary linear system with 1,800 equations. For the mathematical statement it supports, see the [six-switch example](../Proofs/Supplement/SixOutput.lean#L74).

## How the checks work

[check.py](../check.py) verifies the [source inventory](sources.sha256), builds in dependency order and checks the [axiom reports](declarations.txt). It rejects warnings, proof placeholders and unexpected axioms. Each [negative control](mutations.json) replaces the first occurrence of one fragment in a copy of the named module. Lean must reject the change. A rejection establishes that the changed module fails to compile. It does not identify a unique cause of the failure.

[ReplayCheck.lean](ReplayCheck.lean) imports the library dependencies into a separate environment and replays the project declarations there. Lean’s replay API skips partial and unsafe compiler support code. The driver requires every project theorem to be present and collects its transitive axioms.

[statements.py](statements.py) asks Lean for the defining module and source line of each linked declaration. For each of the 35 numbered results and the three connecting theorems, it compares the elaborated type and selected direct proof references with [result-types.tsv](result-types.tsv). The type fingerprints use SHA-256 of Lean 4.8.0’s `reprStr` output with line feeds replaced by spaces. The three rows marked `-` are `endToEnd`, `compile` and `Compiled.reduces`.

[FromEmpty.lean](FromEmpty.lean) reads the compiled declarations as data. It follows references in both types and proofs, then builds a separate environment with no imports at trust level zero. The kernel must reject the proof of [`endToEnd`](../Statements/MainTheorems.lean#L39) when [`compile`](../Statements/PaperReduction.lean#L42) is withheld and accept that same proof once the missing theorem has been checked. The checker compares the 38 types and proof references again after reconstruction.

The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The checks rely on the Lean implementation, its runtime and the integrity of the inputs. They do not interpret the English text of the paper.
