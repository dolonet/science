# Corrections to arXiv:2605.18555v1

These notes refer to the [first arXiv submission](https://arxiv.org/abs/2605.18555v1). The accompanying paper is self-contained. Its only inputs for the three primality checks are the exponents and the printed vectors.

## The criterion numbered 3.1

The printed criterion used the quotient and remainder of $N-1$ divided by $F$. This remainder is always zero. For $1387=19\cdot73$, $F=18$ and $R=77$ the witnesses $a_2=18$ and $a_3=2$ pass the modular conditions. The printed expression is $-616$ and would yield a false positive.

For the BLS discriminant first set $R=(N-1)/F$, then write $R=2Fu+r$ with $0\le r<2F$. The expression is $r^2-8u$. Here $77=36\cdot2+5$, and the discriminant is $9$.

The original program used $R=tF+s$ with $0\le s<F$ and tested $s^2-4t$. For each of its three factored parts, $t$ is even, so $s=r$ and $t=2u$. The two correct expressions agree on those inputs. Their residues modulo $11$ are $8,6,2$, all nonsquares. The original programs and data are identified in [the archive](archive/v1/README.md).

## Earlier computations and available factors

We withdraw the claims of exclusive reliance on elliptic curves, the survey of feasible exponents in Remark 4.4, Table 2 and Appendix B.1, and its proposed limit on the method. See [Morain](https://doi.org/10.1007/3-540-46877-3_10) for $W_{2617}$ and the March 2023 verification records for [$W_{10501}$](https://t5k.org/primes/page.php?id=29287) and [$W_{12391}$](https://t5k.org/primes/page.php?id=27688). In Table 2, $58619$ was marked prime although $58619=11\cdot73^2$.

Partially factored cyclotomic values can contribute. In Appendix B.2, the implication $q\mid\Phi_d(2)\Rightarrow q\equiv1\bmod d$ for primes $q$ fails for $\Phi_6(2)=3$. The conclusion holds when $\operatorname{ord}_q(2)=d$.

For $p=12391$ the original program credits FactorDB at $d=295,2065$ and the Cunningham tables at $d=2478$. Section 5.1 and Appendix A overstated the contents of the deposited files. They report the square-test outcome and aggregate APR-CL timings. Multiplicities can be recovered by exact division, and the discriminant can be recomputed.

## Remark 2.5

The only integer $a\ge2$ for which $a^2-1$ is a power of two is $3$. The inference about uniqueness for [Chua's congruence](https://arxiv.org/abs/2010.02677) was incorrect. For primes $Q\equiv3\bmod8$ and $z^2=2$ over $\mathbb F_Q$, Frobenius sends $z$ to $-z$. Thus $(3+2z)^{(Q+1)/2}=(1+z)^{Q+1}=-1$. Cubing gives the same conclusion for $99+70z$. Both symbols in the original claim are again controlled by $(2/Q)$, since $99^2-1=2\cdot70^2$, $2(99+1)=2\cdot10^2$ and $Q\notin\{5,7\}$. This congruence is unnecessary for the primality certificates.
