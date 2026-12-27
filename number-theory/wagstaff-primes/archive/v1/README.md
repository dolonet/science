# Historical material for arXiv v1

**Read the [errata](../../ERRATA.md) before using the original manuscript.**
The printed criterion in §3.1 can give a false positive. The original program
used a different calculation, valid for these three inputs as explained in
[the correction](../../Wagstaff/Correction.lean). See the [revised paper and
verification instructions](../../README.md) for current results.

## What is preserved

The [Git bundle](wagstaff-bls-primality.bundle) contains all seven commits
and six tags of `dolonet/wagstaff-bls-primality` through
[`ac891ad7`](https://github.com/dolonet/wagstaff-bls-primality/tree/ac891ad7ddb9ad47c0403b547b0ff57041844c6e),
the last revision before the move notice. The [release notes](releases.json)
record the six GitHub releases. None had additional file attachments.

| Material | Where to find it |
| --- | --- |
| Original manuscript | [PDF](paper/wagstaff_bls_primality.pdf) and [TeX](paper/wagstaff_bls_primality.tex) |
| Original documentation | [README](README.original.md) and [reproduction guide](reproducibility.md) |
| Publication records | [Citation](CITATION.cff), [deposit metadata](.zenodo.json) and [deposit instructions](ZENODO.md) |
| Original licenses | [Code and data](LICENSE) and [manuscript](LICENSE-PAPER) |
| Inputs and runs | [Three JSON certificates](../../data/), [five scripts](scripts/) and [three logs](logs/) |

[Zenodo v2.0.1](https://doi.org/10.5281/zenodo.19645478) corresponds to
`8edb18c`. Its version number is independent of the arXiv revision.
The three JSON files and five scripts match the originals byte for byte.
The readable logs here shorten machine-specific paths and omit trailing
spaces. The bundle preserves the original logs and directory structure.

Use the [GP program](../../certificates.gp) for the revised paper and the
[current Python verifier](../../scripts/verify_bls.py) for the archived
inputs. Python optimization disables some checks in the historical scripts.
Some drivers can overwrite certificates in the working directory.

## Restore the historical repository offline

From this directory, choose an unused destination for the mirror and checkout.

```sh
sha256sum --check SHA256SUMS
git clone --mirror ./wagstaff-bls-primality.bundle ./original.git
git -C ./original.git fsck --full --strict
git ls-remote ./original.git | diff -u refs.txt -
git clone --branch main ./original.git ./original
```

The comparison checks the original branch, tags and annotated tag targets
against the [reference list](refs.txt). To inspect the deposited version,
run `git -C ./original switch --detach v2.0.1`.
