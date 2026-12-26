# Sections 4 and 6, Appendix C

The proofs count distinct truth tables on a finite window. On a rectangle, `n` is the vector of positive integer side lengths. Choose a longest axis `l` and write `N = (n l).toNat`, `t = area n l`. The identity `area_volume` gives `N*t = volume n`. Unit axes are allowed.

## Main statements

Unqualified identifiers are in `Grid` or `Grid.Estimates`.

| Manuscript | Lean declaration | Conclusion |
|---|---|---|
| Theorem 8 | `theorem8`, `theorem8_boundary` | Strict probability inequality in cardinal form and sharp boundary loss on rectangles |
| Theorem 12 | `Grid.Longitudinal.theorem12_actual` | All five estimates, including both strict bounds with constant 4 for actual counts |
| Corollary 13 | `Grid.Estimates.corollary13_actual` | First corrections for failure and partial searches, for any rectangle with `N ≥ 2` and `t ≥ d` |
| Corollary 14 | `corollary14` | Three finite relative error bounds at the same threshold |
| Section 4 | `group_probability`, `multiple_sub`, `shared_numerator` | Per-group bound with equality for two placements, strict sample inclusion and equality of representable members |
| Table 2 | `sample_numerator`, `sample_denominator`, `multiple_card`, `multiple_ratio` | Exact cardinalities and ratio for the two restricted samples |
| Strips | `strip_actual`, `information_limit`, `row_constants`, `width_two` | Five proportions, normalized logarithm of dictionary count and special values |
| Appendix C.1 | `transverse_rectangles`, `transverse_faces` | Uniform bounds on smaller transverse boxes and missed faces |
| Appendix C.1 | `patch_remainder_lower`, `search_remainder_lower`, `patch_strict`, `search_strict` | The two lower bounds and strict dominance over truncation for `N,t ≥ 2` |
| Appendix C.2 | `close_rectangle`, `growing_counts` | Each normalized count differs from one by at most `23 t² (2/3)^t` and tends to one as `t` grows, even with varying dimension |
| Appendix C.2 | `representable_limit`, `conditional_limit`, `movable_equivalent`, `movable_limit` | Representation tends to one, representation conditional on mobility tends to zero, and mobility is asymptotic to failure and tends to zero |
| Appendix C.3 | `partialCount`, `tailMass`, `remove`, `partialError_rectangles` | Exact partition of partial searches by box, bounds on each piece and the aggregate error |
| Corollary 14 | `rectangular_samples`, `binary_samples`, `square_sharp` | Limits of the actual sample proportions for fixed dimension and binary cubes, and the sharp equivalent on squares |

## Conventions and proof details

All counts are natural numbers. Normalized counts, probabilities and bounds use rational arithmetic. The definition `Converges` quantifies over every positive rational tolerance and every sufficiently large natural index. The definition `Equivalent f g` says that the quotient tends to one. These definitions suffice because both the finite proportions and the comparison sequences are rational. No passage to a real-valued probability space is used.

The exponent `exponent N t = 2*t - t/N` uses natural division. This equals the ceiling of the exponent in the paper. Since both decay bases are between zero and one, the corresponding exponential bound is at least as strong. The constants for the first corrections are explicit functions of the dimension. The proof of the tail estimate splits according to whether the largest shortening exceeds six. In the large case the geometric sum factors over the axes.

For the multiplicity bound in C.1, pick any shortened transverse axis of one member of a fiber with fixed transverse volume and fixed longitudinal side. The product of the remaining transverse lengths of the screen is bounded by the loss of that member. Projection to these axes is injective on the fiber because the omitted length is determined by the product.

The structures `Decomposition` and `FaceData` separate estimates from enumeration. For concrete grids use `Grid.theorem12` and `Grid.faceData`. The latter constructs the event bounds, shortening estimates and exact decomposition from the rectangle hypotheses. The sequence type `Grid.Rectangles` permits gaps and repetitions in the widths. The sequence in `growing_counts` can also change dimension. The asymptotic declarations leave the enumeration of the numerical table entries to the separate finite checks.
