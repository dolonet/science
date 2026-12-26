# Historical material for arXiv v1

The scripts are preserved for provenance only. Use [the GP program](../../certificates.gp) to check the paper and [the Python verifier](../../scripts/verify_bls.py) to check the archived inputs. The old programs contain removable Python assertions, including a primality check that is disabled by Python optimization. Some drivers write into the working directory. Running them next to the frozen data risks overwriting a certificate.

- [Original public source at ac891ad7](https://github.com/dolonet/wagstaff-bls-primality/tree/ac891ad7ddb9ad47c0403b547b0ff57041844c6e) includes the old manuscript, publication metadata and release instructions.
- [Zenodo v2.0.1](https://doi.org/10.5281/zenodo.19645478) contains the snapshot at [8edb18c](https://github.com/dolonet/wagstaff-bls-primality/tree/8edb18c239d86b3cb3b83b34a24bd1e1b8d3139d). Its version number is independent of the arXiv revision. The three original certificates are shared with [the data directory](../../data/).
- The five files in [scripts](scripts/) preserve the original logic. The three files in [logs](logs/) record the original runs. Machine-specific output paths have been shortened. Neither the old hardware timings nor the historical discovery labels enter the current primality checks.

The original program used the quotient and remainder of R divided by F. For each of the three archived products that quotient is even. See [the correction](../../Wagstaff/Correction.lean) and [the errata](../../ERRATA.md). General claims in old comments should be read in light of this correction.
