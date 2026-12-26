# Reading the formalization

The entry point for the [paper](release/wagstaff_primes_v2.0.pdf) is [Wagstaff.parity_three](Wagstaff/Certificates.lean).

~~~lean
Wagstaff.parity_three :
  Nat.Prime ((2 ^ 2617 + 1) / 3) ∧
  Nat.Prime ((2 ^ 10501 + 1) / 3) ∧
  Nat.Prime ((2 ^ 12391 + 1) / 3)
~~~

The three conjuncts are closed statements. [Basic.lean](Wagstaff/Basic.lean) defines `number p` by natural number division. For odd exponents the division is exact. The first three cases use the vectors in [ParityLists.lean](Wagstaff/ParityLists.lean). The last two take prefixes of lengths 24 and 12 and append the [PrimePages entries](data/primepages.json).

| Case file | Exact statement | GP output row |
|---|---|---|
| [Parity2617](Wagstaff/Parity2617.lean) | `Wagstaff.parity_2617 : Nat.Prime (Wagstaff.number 2617)` | `row2617` |
| [Parity10501](Wagstaff/Parity10501.lean) | `Wagstaff.parity_10501 : Nat.Prime (Wagstaff.number 10501)` | `row10501` |
| [Parity12391](Wagstaff/Parity12391.lean) | `Wagstaff.parity_12391 : Nat.Prime (Wagstaff.number 12391)` | `row12391` |
| [Short10501](Wagstaff/Short10501.lean) | `Wagstaff.short_10501 : Nat.Prime (Wagstaff.number 10501)` | `shortRow10501` |
| [Short12391](Wagstaff/Short12391.lean) | `Wagstaff.short_12391 : Nat.Prime (Wagstaff.number 12391)` | `shortRow12391` |

## From the criterion to the numbers

All local names below are in the `Wagstaff` namespace.

| Paper | Lean declarations | Mathematical content |
|---|---|---|
| §1 | [middle_odd, odd_digits_nonsquare](Wagstaff/Digits.lean) | The middle digit is odd. With two odd digits the discriminant is 5 modulo 8, including for negative discriminants. |
| §1 | [example17, parity_17](Wagstaff/Example.lean), [without_p_10501](Wagstaff/Parity10501.lean) | Arithmetic and primality for the small example, and the failure of the size bound without 10501 for the specified 28 entries |
| §2 | [three_not_dvd, orderOf_two, two_mul_dvd_sub_one, base_two_gcd](Wagstaff/Order.lean) | For a prime $p>3$, the order of 4 modulo 9 excludes the divisor 3. The order of 2 at every prime divisor is $2p$ without a Fermat hypothesis. Using 2 as a witness gives gcd equal to the whole subject. |
| §2 | [prime_of_odd_digit, parity_criterion](Wagstaff/Parity.lean) | No carry is possible at a composite. The Wagstaff case combines the congruence modulo $2p$ with Pocklington's congruence for the list product. |
| §3 | [ParityEligible, ParityRanks, ParityMinimal, paritySwap12391](Wagstaff/ParityMinimal.lean) | Exact prime powers, candidate counts, rank of the last entry, restricted minima and both outcomes of the substitution |
| §§3–4 | [TableRow, HasBits](Wagstaff/ParityCheck.lean), [additional_primes](Wagstaff/Certificates.lean) | All six columns, the binary lengths by consecutive powers of two, and 58 distinct additional primes in the three archive-based lists |
| §5 | [parityChecks, parity_of_checks](Wagstaff/ParityCheck.lean) | Converts the kernel evaluation of the modular powers and numerical checks into all hypotheses of the criterion |
| §5 | [primeStep](Wagstaff/Step.lean), [row elaborator](Wagstaff/Inputs/Replay.lean) | Verifies the auxiliary curve certificates from the terminal primes up |

The formal criterion even allows repeated entries. [Pocklington's test in PrimeCert](https://github.com/b-mehta/PrimeCert/blob/347146fc4086cc40987abbcb0f286d6d036154ca/PrimeCert/Pocklington.lean) yields the full power of each listed prime in the list product. Each actual vector is duplicate-free, as recorded in its table row. A successful check excludes a zero residue before subtraction when $N>1$.

The case for 2617 checks primality of the exponent by `norm_num`. The two larger exponents and the replacement entry 1898685496465999273 use [Inputs/Extra.lean](Wagstaff/Inputs/Extra.lean). Of the 58 additional primes in the first three certificates, 41 use curve chains in [W2617](Wagstaff/Inputs/W2617.lean), [W10501](Wagstaff/Inputs/W10501.lean) and [W12391](Wagstaff/Inputs/W12391.lean). The rest use direct checks in [Small](Wagstaff/Inputs/Small.lean) or Extra. [PrimePages.lean](Wagstaff/Inputs/PrimePages.lean) checks three more chains for the shorter lists.

A curve step requires $(q-2)^2>4n$ for child prime $q$ and subject $n$. Three chains end early with direct checks of the remaining subjects. Lean uses 243 of the 246 saved steps.

## Minimum for each archived list

Each `parityEligible` declaration checks the list of primes remaining after removing 2 and the exponent wherever present. It checks divisibility at the recorded exponent and nondivisibility at the next exponent. `ParityEligible.exponent` identifies this exponent with the one in mathlib's factorization of $N-1$. The `parityRanks` declarations check the prefix and final entry used by each certificate.

~~~lean
Wagstaff.parityMinimal2617  : Wagstaff.ParityMinimal 2617 15 Wagstaff.eligible2617 Wagstaff.list2617
Wagstaff.parityMinimal10501 : Wagstaff.ParityMinimal 10501 28 Wagstaff.eligible10501 Wagstaff.list10501
Wagstaff.parityMinimal12391 : Wagstaff.ParityMinimal 12391 15 Wagstaff.eligible12391 Wagstaff.list12391
~~~

`ParityMinimal` quantifies over every shorter subpermutation of the eligible primes. Even giving each prime its full power, the product with $2p$ has cube strictly below $N$. The product bound is [selection_product_bound](Wagstaff/Minimal.lean). The [reproduction commands](README.md#checking-the-results) compare the literal inputs in Lean to the archive, TeX, JSON, GP code and PDF. These comparisons run outside Lean.

## Additional results and audit

- [Correction.lean](Wagstaff/Correction.lean) includes the counterexample at 1387, the relation between the two correct divisions, and the base-99 identity in the [errata](ERRATA.md). [Chua.lean](Wagstaff/Chua.lean) establishes the necessary base-3 congruence. It is never used to infer primality.
- [Wagstaff.three](Wagstaff.lean) retains the separate discriminant certificates in [W2617](Wagstaff/W2617.lean), [W10501](Wagstaff/W10501.lean) and [W12391](Wagstaff/W12391.lean). These use `PrimeCert.pocklington3_certK` and lists of 17, 30 and 16 primes including 2. See [Criterion.lean](Wagstaff/Criterion.lean) and [Selections.lean](Wagstaff/Selections.lean) for the corresponding criterion, bounds and residues.
- [Audit.lean](Audit.lean) checks the imported Wagstaff statements for unexpected axioms. It walks the transitive dependencies of each of the five applications to check the order and parity steps and exclude the older conclusions and discriminant checker. The two shorter applications must also be independent of the three original applications. A separate check verifies that `parity_three` uses each of its three components. Run `lake env lean Audit.lean` after `lake build` for the precise types and axiom lists.
- The provenance of historical records, replay of archived witnesses and the optional base-7 check are outside the Lean conclusions. No external primality verdict is assumed.
