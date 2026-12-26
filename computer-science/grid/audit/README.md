# Checking the Grid proofs

Run the following from the directory containing [check.py](../check.py) with the pinned Lean toolchain and Python 3.10 or later.

~~~sh
lake exe cache get
python3 -IB check.py --jobs 3
~~~

For an offline check with an existing build of the pinned dependencies, use `python3 -IB check.py --packages /path/to/.lake/packages --jobs 3`. The package directory should contain mathlib and its dependencies with their Lean 4.8 build trees. The driver checks the Git revisions where repository metadata is present.

## What the driver checks

1. **Sources.** The driver compares each Lean input with [sources.sha256](sources.sha256), checks the import graph and compiles the modules into a fresh temporary directory. The root must import every proof module. The build rejects warnings.
2. **Statements.** Lean prints the types of 761 declarations from [MainTheorems.lean](../Statements/MainTheorems.lean). The driver rejects duplicate selections, then compares their names, order and full output with [result-types.txt](result-types.txt). Use `--statements listing.txt` to save a copy under a new name.
3. **Dependencies.** [Audit.lean](Audit.lean) uses the dependency traversal behind Lean's `#print axioms` on all theorems in the 1249 Grid modules, including private and generated lemmas. The only permitted dependencies are `propext`, `Quot.sound` and `Classical.choice`.
4. **Repeated names.** [Overlap.lean](Overlap.lean) checks that repeated declarations have identical types. The audit finds 68 repeated entries among 47 generated equation lemmas across modules. This accounts for the difference between 15,796 theorem entries and 15,728 distinct theorem names.
5. **Kernel replay.** [Replay.lean](Replay.lean) starts at trust level zero with only external imports. It rejects project axioms and checks that every Grid theorem occurs in the resulting environment. Lean replays 26,725 distinct safe declarations, including all 15,728 theorems. Generated partial and unsafe compiler support declarations are outside the replay.

The replay uses the same Lean kernel as the compiler. To compare the definitions and hypotheses with the manuscript, follow the [statement index](../STATEMENTS.md). Inspect the [recognition statement](../Proofs/Grid/ClassificationTheorem.lean), [budget language](../Proofs/Grid/SingleTargets.lean) and [external premise for approximation](../Proofs/Grid/GreedyRunPhysicalFinal.lean). A dependency audit alone cannot detect an unintended hypothesis.
