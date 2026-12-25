# Reading the formalization

Start at [Wagstaff.three](Wagstaff.lean). It gives the three conclusions of Result 4.2 with no hypotheses. [Basic.lean](Wagstaff/Basic.lean) defines `number p` by natural number division. For odd exponents the division is exact.

| Revised manuscript | Lean declarations in namespace Wagstaff | What is checked |
|---|---|---|
| §1.2 | [counterexample, evenQuotient](Wagstaff/Correction.lean) | The false positive at 1387 and the relation between the two correct divisions |
| Proposition 2.1 | [number_mod_eight, sqrt_two_frobenius, chua_three, number_chua_three](Wagstaff/Chua.lean) | Necessity in any commutative algebra over the prime field with an element squaring to 2 |
| Criterion 3.1 | [bls](Wagstaff/Criterion.lean) | The general sufficient condition, allowing a separate witness for each prime |
| Tables 1 and 2 | [archiveSplit2617, shortSplit2617 and the corresponding declarations for 10501 and 12391](Wagstaff/Selections.lean) | Exact divisibility, coprimality, evenness, cubic bound, discriminant positivity and residues, and exclusion of every square |
| Proposition 4.1 | [MinimalEven, selection_product_bound](Wagstaff/Minimal.lean), [minimal2617, minimal10501, minimal12391](Wagstaff/Selections.lean) | Every shorter submultiset of the listed odd weights fails the size test with 2 included |
| Result 4.2 | [prime_2617](Wagstaff/W2617.lean), [prime_10501](Wagstaff/W10501.lean), [prime_12391](Wagstaff/W12391.lean) | The three short BLS certificates with base 3 and modulus 5 |
| §5.3 | [primeStep](Wagstaff/Step.lean), [row elaborator](Wagstaff/Inputs/Replay.lean) | An auxiliary prime follows from a verified curve step, a smaller prime and the elementary point bound |

## Dependencies of the three conclusions

Each application calls [PrimeCert.pocklington3_certK](https://github.com/b-mehta/PrimeCert/blob/347146fc4086cc40987abbcb0f286d6d036154ca/PrimeCert/Pocklington3.lean) with parameters 3, 1, 1 and witness modulus 5. This checks an instance of the general BLS test. The separate [bls](Wagstaff/Criterion.lean) declaration follows the paper's simpler cubic-bound argument. The Chua condition is never used to infer primality.

There are 60 distinct odd inputs and a shared factor 2. [Small](Wagstaff/Inputs/Small.lean) handles 20 inputs directly. The remaining 41 are in the chains for [2617](Wagstaff/Inputs/W2617.lean), [10501](Wagstaff/Inputs/W10501.lean) and [12391](Wagstaff/Inputs/W12391.lean). A step uses the conservative inequality $(q-2)^2>4n$ for a child prime $q$ and subject $n$. Three chains end early with direct checks of their remaining subjects. The [additional 99 primes](Wagstaff/Inputs/Extra.lean) belong only to the full archive.

The minimality statements range over explicit lists of prime powers, with one entry per distinct odd prime. The Python checks in the [verification guide](README.md#checking-the-results) bind these weights and the selected short lists to the original JSON. The cyclotomic attribution, historical witness replay, optional base-7 check and decimal transcription are separate reproducibility checks. They are outside the dependencies of the three Lean conclusions.
