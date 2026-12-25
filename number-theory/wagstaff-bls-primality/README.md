# Three Brillhart-Lehmer-Selfridge primality proofs for Wagstaff numbers

Alexey Dolotov · [arXiv:2605.18555](https://arxiv.org/abs/2605.18555) · [Revised PDF](release/wagstaff_bls_primality_v2.0.pdf) · [TeX](paper/wagstaff_bls_primality_v2.0.tex) · [Statement index](STATEMENTS.md)

For each of three known primes $N=(2^p+1)/3$, the revised paper gives a short BLS certificate. Multiply the odd primes in Appendix A by one another and by 2 to get $F$. All the gcd checks use base 3. In the division $R=(N-1)/F=2Fu+r$, the discriminant $r^2-8u$ is always 3 modulo 5, which excludes a square.

| $p$ | Digits in $N$ | Original checks | Short checks | $F$ bits (short) | $D$ mod 5 |
|---:|---:|---:|---:|---:|---:|
| 2617 | 788 | 22 | 17 | 873 | 3 |
| 10501 | 3161 | 103 | 30 | 3529 | 3 |
| 12391 | 3730 | 61 | 16 | 4169 | 3 |

The short counts are minimal for even products from each archived list under $F^3>N$. This statement does not compare different factor lists or other size bounds.

**Correction to [v1](https://arxiv.org/abs/2605.18555v1).** The printed formula divided $N-1$ by $F$, so its remainder was always zero. The [counterexample](Wagstaff/Correction.lean) is $1387=19\cdot73$. The archived program divided $R$ by $F$ and used a different expression. It gives the same integer discriminant as the revised test on the three original products. The revision also credits previous BLS computations for [10501](https://t5k.org/primes/page.php?id=29287) and [12391](https://t5k.org/primes/page.php?id=27688), and withdraws the claimed survey limit and uniqueness assertion for Chua bases.

## Checking the results

Run from `number-theory/wagstaff-bls-primality`. The two routes share the numerical subjects and prime lists. Neither requires online factor tables.

### Lean

[Wagstaff.three](Wagstaff.lean) states all three primality conclusions with literal exponents and no hypotheses. With Git and elan available, use the [pinned Lean 4.37.0 toolchain](lean-toolchain) and [manifest](lake-manifest.json). The first build downloads dependencies. Limiting Lean threads controls peak memory.

~~~sh
export LEAN_NUM_THREADS=3
lake exe cache get Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity \
  Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point \
  Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms Mathlib.Data.Fintype.Option \
  Mathlib.Tactic.NormNum.Prime Mathlib.Data.Nat.Squarefree Mathlib.Algebra.BigOperators.ModEq \
  Mathlib.RingTheory.Multiplicity Mathlib.Tactic.NormNum.PowMod Mathlib.Tactic.IntervalCases \
  Mathlib.Tactic.Order Mathlib.Data.Nat.ChineseRemainder Mathlib.Data.Nat.Totient \
  Mathlib.Data.Finset.Pairwise
lake build
lake env lean Audit.lean
lake env leanchecker -v Wagstaff
~~~

The cache command selects mathlib dependencies used here. The default build checks the paper statements and all 160 distinct archived input primes. To check a single case use, for example, `lake build Wagstaff.W2617`. The two large cases can take several minutes. A C compiler warning about bit-field truncation in the generated HexPrimality table may appear during dependency compilation.

[Audit.lean](Audit.lean) checks the imported Wagstaff declarations against the standard axiom list and prints the combined statement. The last command asks the Lean kernel to replay this project's modules from their imports. This is a separate check with the same kernel. It uses more memory than the ordinary build.

[PrimeCert](https://github.com/b-mehta/PrimeCert) implements the BLS check. [Hex](https://github.com/leanprover/hex-ecpp-theory) supplies the curve arithmetic for 41 auxiliary primes. PARI proposed the chains in [inputs.json](data/inputs.json). The kernel verifies the checked steps and the terminal primes. Building the formalization requires neither GP nor Python.

### Arithmetic and the printed data

Use Python 3.10 or later and PARI/GP (tested with 2.15.4). The optional gmpy2 package accelerates modular arithmetic. Poppler's pdftotext is required for the PDF comparison.

~~~sh
python3 -B scripts/test_verify_bls.py
python3 -O -B scripts/test_verify_bls.py
python3 -B scripts/verify_bls.py --also-seven
python3 -B scripts/inputs.py --pari
python3 -B scripts/selections.py
python3 -B scripts/cases.py
python3 -B scripts/paper.py --gp --pdf release/wagstaff_bls_primality_v2.0.pdf
~~~

- [verify_bls.py](scripts/verify_bls.py) uses the APR-CL option of GP for every entry, reconstructs the exact powers and both products, checks the original and short witnesses, and runs the Chua congruence. This route is independent of ECPP. The optional flag checks base 7 on the original lists. A single certificate path restricts verification to that case.
- [inputs.py](scripts/inputs.py) compares the generated Lean declarations to the saved chains and original subjects. The flag also asks GP to validate the complete chains. [selections.py](scripts/selections.py) and [cases.py](scripts/cases.py) check the weight lists and formal applications. These comparisons link the serialized data to the numerals in Lean.
- [paper.py](scripts/paper.py) compares the printed lists with the selected inputs. The two flags run the exact GP function in the manuscript and compare all decimal entries extracted from the typeset PDF. Only use the GP option on trusted TeX source.
- The four rendering scripts accept `--write` to refresh generated material. Normal checks are read-only. The Python arithmetic checker does not call the old discovery programs.

To typeset the paper with pdfLaTeX, run the following from the same directory.

~~~sh
out=$(mktemp -d)
for pass in 1 2 3; do
  pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$out" \
    paper/wagstaff_bls_primality_v2.0.tex || exit 1
done
python3 -B scripts/paper.py --pdf "$out/wagstaff_bls_primality_v2.0.pdf"
~~~

## Sources and licenses

The [three original JSON files](data/) are byte-for-byte copies from [Zenodo v2.0.1](https://doi.org/10.5281/zenodo.19645478). That version identifies the original data deposit. The [historical drivers and logs](archive/v1/) come from [the original repository](https://github.com/dolonet/wagstaff-bls-primality/tree/ac891ad7ddb9ad47c0403b547b0ff57041844c6e). See [CITATION.cff](CITATION.cff) for citation details.

[MIT](LICENSE) covers the original code and data, [CC BY 4.0](LICENSE-PAPER) covers the paper and [Apache 2.0](LICENSE-APACHE) covers the adaptation in [Step.lean](Wagstaff/Step.lean).
