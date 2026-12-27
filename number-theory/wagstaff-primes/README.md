# Short N-1 certificates for three Wagstaff primes

Alexey Dolotov · [arXiv:2605.18555](https://arxiv.org/abs/2605.18555) · [Revised PDF](release/wagstaff_primes_v2.0.pdf) · [TeX](paper/wagstaff_primes_v2.0.tex) · [Statement index](STATEMENTS.md)

The [four-page paper](release/wagstaff_primes_v2.0.pdf) gives five certificates for three known Wagstaff primes $N=(2^p+1)/3$. Read the small example with $p=17$ on page 1, then try the full certificates with [PARI/GP](certificates.gp) or follow [the Lean argument](STATEMENTS.md).

The key step is to include $2p$ in $F$ before choosing any additional primes. Every prime divisor of $N$ is already $1$ modulo $2p$. For the remaining primes we use base 3. Once $F^3>N$, the final check asks whether $\lfloor N/F^2\rfloor$ is odd.

## Checking the results

To reproduce the code linked in the paper in a fresh checkout, run

~~~sh
git clone https://github.com/dolonet/science.git
cd science
git switch --detach 11c9f85cc165ad6d0fb3fbbaa2e5303924bb3ec4
cd number-theory/wagstaff-primes
~~~

If you already have this directory, run the commands below from it. Both verification routes use the same lists and work without online factor tables.

### PARI/GP

With PARI/GP 2.15.4, run

~~~sh
gp -fq -s 134217728 < certificates.gp
~~~

The first three rows reproduce the table in §3. The last two use the shorter lists from §4. Each call checks primality of the inputs by APR-CL, divisibility, size, parity, one Fermat congruence and $k$ gcd conditions. The checker expects a nonempty vector and returns zero on failure. This route uses no elliptic-curve certificates.

| $p$ | $k$ | bits of $B^3$ | bits of $N$ | bits of $F^3$ | leading digit mod 8 |
|---:|---:|---:|---:|---:|---:|
| 2617 | 15 | 2591 | 2616 | 2629 | 1 |
| 10501 | 28 | 10399 | 10500 | 10514 | 3 |
| 12391 | 15 | 12358 | 12390 | 12540 | 5 |
| 10501 | 26 | 10274 | 10500 | 10533 | 5 |
| 12391 | 13 | 11929 | 12390 | 12540 | 3 |

Here $F=2p q_1\cdots q_k$ and $B=F/q_k$. For $p=12391$ the 15 largest archived powers already clear the bound, but the leading digit is even. Replacing the fifteenth prime by the sixteenth changes its parity. The [JSON lists](data/parity.json) record the exact decimal entries and ranks.

**Scope of the minimum.** In the first three rows, keep $2p$ fixed. The $k-1$ largest remaining prime powers from each [archived list](https://doi.org/10.5281/zenodo.19645478) give $B$, and $B^3<N$. Thus $k$ is minimal for these candidates and the bound $F^3>N$. Checking minimality requires the archive. Checking primality requires only the printed vectors and exponents.

**Two shorter lists.** The PrimePages verification logs of 13 March 2023 print three more primes in full under `Helper File`. For [10501](https://t5k.org/primes/page.php?id=29287) keep the first 24 entries and append two primes. For [12391](https://t5k.org/primes/page.php?id=27688) keep the first 12 and append one. The [supplement](data/primepages.json) gives the exact numbers and record IDs. These primes come from outside the archived witness lists. In these two rows $B$ simply drops the last entry in the printed order. Neither row claims a minimum.

### Lean

[Wagstaff.parity_three](Wagstaff/Certificates.lean) gives all three primality conclusions without hypotheses. With Git and elan available, use the [pinned Lean 4.37.0 toolchain](lean-toolchain) and [manifest](lake-manifest.json). The first build fetches dependencies. The cache command selects the mathlib imports used here.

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

For one small case run `lake build Wagstaff.Parity2617`. The command `lake build Wagstaff.Certificates` checks the three archive-based certificates. Use `lake build Wagstaff.Short10501 Wagstaff.Short12391` for the two shorter ones. The default target includes all five, the minimality results, corrections, 160 archived input primes, three new primes and a separate discriminant verification. The two large cases can take several minutes.

[Audit.lean](Audit.lean) lists the statements, checks axioms and inspects each of the five applications separately. It rejects shortcuts via the older primality results or the BLS discriminant checker. The two shorter certificates must also be independent of all three archive-based conclusions. The final command replays all local modules in Lean’s kernel. This can take substantially more memory than the ordinary build. One run with four Lean threads used about 20 GiB. Lower `LEAN_NUM_THREADS` on smaller machines. The C compiler can warn about a truncated bit field in the generated HexPrimality table. The kernel checks the resulting mathematical terms separately.

[PrimeCert](https://github.com/b-mehta/PrimeCert) supplies Pocklington's order argument and modular arithmetic. [Hex](https://github.com/leanprover/hex-ecpp-theory) supplies elliptic-curve arithmetic for 44 auxiliary primes. Lean verifies the steps it uses from the [41 original chains](data/inputs.json) and [three further chains](data/primepages-chains.json) and checks the terminal primes. Building the formalization requires neither GP nor Python.

### Data, typesetting and regression tests

Use Python 3.10 or later, PARI/GP and Poppler's `pdftotext`. The optional gmpy2 package accelerates modular arithmetic.

~~~sh
python3 -B scripts/tables.py
python3 -B scripts/parity.py
python3 -B scripts/parity_minimal.py
python3 -B scripts/inputs.py --pari
python3 -B scripts/paper.py --gp --pdf release/wagstaff_primes_v2.0.pdf
python3 -B scripts/test_parity.py
python3 -O -B scripts/test_parity.py
~~~

- [tables.py](scripts/tables.py) derives the three selections from the archived witness keys, checks the table and constructs the two shorter vectors. [parity.py](scripts/parity.py) and [parity_minimal.py](scripts/parity_minimal.py) compare the Lean numerals, prime references and eligible lists against the JSON files.
- [inputs.py](scripts/inputs.py) compares the auxiliary Lean declarations with the saved chains and original subjects. The flag also asks GP to validate the complete chains.
- [paper.py](scripts/paper.py) checks the decimal strings, table and GP program in TeX, the standalone file and the PDF. The GP flag executes the code from the manuscript. Use it only with trusted source. The tests include invalid vectors, the rejected fifteenth prime and changes to both shorter certificates.

To rebuild the document with pdfLaTeX, run

~~~sh
out=$(mktemp -d)
for pass in 1 2 3; do
  pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$out" \
    paper/wagstaff_primes_v2.0.tex || exit 1
done
python3 -B scripts/paper.py --pdf "$out/wagstaff_primes_v2.0.pdf"
~~~

### Earlier certificates and corrections

[Errata for arXiv v1](ERRATA.md) describe the false positive at 1387, the archived program and prior verifications. For reproducibility we retain the archive with 22, 103 and 61 witnesses and the intermediate discriminant certificates with 17, 30 and 16 witnesses. The latter count every prime including 2. The paper counts only additional primes beyond $2p$.

~~~sh
python3 -B scripts/verify_bls.py --also-seven
python3 -B scripts/selections.py
python3 -B scripts/cases.py
python3 -B scripts/test_verify_bls.py
python3 -O -B scripts/test_verify_bls.py
~~~

[verify_bls.py](scripts/verify_bls.py) replays the original and intermediate witnesses and the auxiliary Chua congruence. Its optional flag tests base 7 on the original lists. [selections.py](scripts/selections.py) and [cases.py](scripts/cases.py) check the corresponding Lean files. The historical discovery scripts are never invoked.

## Sources and licenses

The [three original JSON files](data/) are byte-for-byte copies from [Zenodo v2.0.1](https://doi.org/10.5281/zenodo.19645478). The [v1 archive](archive/v1/) includes the original manuscript, drivers, logs, release notes and a complete offline copy of the historical Git repository. Read the [errata](ERRATA.md) with the original manuscript. See [CITATION.cff](CITATION.cff) for citation details.

[MIT](LICENSE) covers the original code and data, [CC BY 4.0](LICENSE-PAPER) covers the paper and [Apache 2.0](LICENSE-APACHE) covers the adaptation in [Step.lean](Wagstaff/Step.lean).
