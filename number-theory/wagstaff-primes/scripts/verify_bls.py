"""Replay the three archived Wagstaff BLS certificates, or one specified by path.

Requires Python 3.10+ and PARI/GP. gmpy2 is optional for faster arithmetic.
The JSON digests identify the input. All arithmetic follows from p and the
list of (q, witness) pairs. No generator, factor tables or network are used.
"""

import argparse
import hashlib
import json
import math
from pathlib import Path
import re
import subprocess
import sys

try:
    from gmpy2 import mpz
except ImportError:
    mpz = int


DATA = Path(__file__).resolve().parents[1] / "data"
# Canonical SHA-256 from arXiv:2605.18555v1 and archived (r, u, D) mod 11.
CASES = {
    2617: ("823fad79bef1f5eb27218245068da27ee0790991bb28b328482ddda93cf1c719", (1, 6, 8)),
    10501: ("c7b3d40558d723e2818a147f9f7cfca11ae58601bbf0e7dceb1bb5d442c39ea5", (9, 8, 6)),
    12391: ("1b0dc924417d9fa7411c1bc830b7114adaac3782c0c10e82938dce848f063570", (5, 7, 2)),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        require(key not in obj, f"duplicate JSON key {key!r}")
        obj[key] = value
    return obj


def read_certificate(path):
    match = re.fullmatch(r"bls_certificate_w([1-9][0-9]*)\.json", path.name)
    require(match and int(match[1]) in CASES, "expected a published certificate filename")
    p = int(match[1])
    cert = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)
    canonical = json.dumps(cert, sort_keys=True, separators=(",", ":"), allow_nan=False)
    digest = hashlib.sha256(canonical.encode("ascii")).hexdigest()
    require(digest == CASES[p][0], f"W_{p} canonical SHA-256 mismatch")
    return p, cert, digest


def aprcl(primes):
    # GP may return success on a diagnostic. Check the entire transcript.
    commands = "".join(f"print(isprime({q}, 2))\n" for q in primes)
    gp = subprocess.run(
        ["gp", "-f", "-q", "-s", "67108864", "--default", "nbthreads=1"],
        input=commands, text=True,
        capture_output=True, timeout=120,
    )
    require(gp.returncode == 0 and not gp.stderr, f"GP exit {gp.returncode}: {gp.stderr}")
    lines = gp.stdout.splitlines()
    require(len(lines) == len(primes), "unexpected GP output length")
    for q, result in zip(primes, lines, strict=True):
        require(result == "1", f"APR-CL rejected q={q} or returned {result!r}")


def prime_powers(n, primes):
    """Extract every listed prime to its full multiplicity in n-1."""
    require(n > 1 and n % 2 == 1, "expected odd N > 1")
    r = n - 1
    powers = {}
    for q in primes:
        require(q >= 2 and r % q == 0, f"invalid or repeated divisor q={q}")
        powers[q] = 1
        while r % q == 0:
            r //= q
            powers[q] *= q
    return powers


def split(n, powers):
    f = math.prod(powers.values())
    r = (n-1) // f
    require(f * r == n - 1 and math.gcd(f, r) == 1, "invalid split of N-1")
    require(f % 2 == 0 and f**3 > n, "need even F with F^3 > N")
    return f, r


def minimal_even(n, powers):
    """Keep 2^v, then take the largest odd prime powers until F^3 > N.

    Every shorter even selection has product at most the preceding prefix.
    The claim concerns only selections from this archived list.
    """
    require(2 in powers, "missing power of 2")
    selected = {2: powers[2]}
    previous, f = 1, powers[2]
    for q in sorted(powers.keys() - {2}, key=powers.get, reverse=True):
        if f**3 > n:
            break
        selected[q] = powers[q]
        previous, f = f, f * powers[q]
    require(previous**3 <= n < f**3, "minimal prefix did not cross the exact threshold")
    return selected, previous


def check_discriminant(f, cofactor, modulus):
    u, r = divmod(cofactor, 2*f)
    d = r*r - 8*u
    require(d > 0 and math.isqrt(d)**2 != d, "expected positive nonsquare")
    require(all(i*i % modulus != d % modulus for i in range(modulus)),
            f"square residue mod {modulus}")
    return r % modulus, u % modulus, d % modulus


def quotient_powers(x, primes, n):
    """Yield (q, x^(product(primes)/q) mod n) by splitting the product."""
    require(primes, "empty prime list")
    if len(primes) == 1:
        yield primes[0], x
        return
    mid = len(primes) // 2
    left, right = primes[:mid], primes[mid:]
    yield from quotient_powers(pow(x, math.prod(right), n), left, n)
    yield from quotient_powers(pow(x, math.prod(left), n), right, n)


def check_witnesses(n, witnesses):
    require(witnesses, "empty witness set")
    groups = {}
    for q, a in witnesses.items():
        require(type(a) is int and 1 < a < n, f"invalid witness for q={q}")
        groups.setdefault(a, []).append(q)
    n = mpz(n)
    for a, primes in groups.items():
        require(pow(mpz(a), n-1, n) == 1, f"Fermat check failed for a={a}")
        # The product divides N-1 because split and APR-CL checked the list.
        root = pow(mpz(a), (n-1) // math.prod(primes), n)
        for q, power in quotient_powers(root, primes, n):
            require(math.gcd(power-1, n) == 1, f"gcd check failed for q={q}, a={a}")


def chua(n):
    """Left-to-right powering of (3 + 2 sqrt(2)) in the quadratic ring."""
    exponent = (n+1) // 2
    n = mpz(n)
    x, y = mpz(1), mpz(0)
    for bit in bin(exponent)[2:]:
        x, y = (x*x + 2*y*y) % n, 2*x*y % n
        if bit == "1":
            x, y = (3*x + 4*y) % n, (2*x + 3*y) % n
    return x == n-1 and y == 0


def coverage(p, f, largest=None):
    """Reconstruct Phi_d(2) and classify coverage by 3F/2, excluding Phi_1=1."""
    phi = {}
    # Exact entries in the archived cyclotomic products. The record for 10501
    # contains two genuinely partial contributions.
    portions = {3500: 21001*52501*304501, 10500: 10501*60018001} if p == 10501 else {}
    product = 1
    full, partial, missing = [], {}, []
    for d in range(1, p):
        if (p-1) % d:
            continue
        lower = math.prod(v for e, v in phi.items() if d % e == 0)
        value, rem = divmod(2**d-1, lower)
        require(rem == 0, f"nonintegral cyclotomic value at d={d}")
        phi[d] = value
        if d == 1:
            continue
        covered = math.gcd(value, 3*f//2)
        product *= covered
        if covered == value:
            full.append(d)
        elif covered == 1:
            missing.append(d)
        else:
            require(portions.get(d) == covered, f"wrong partial contribution at d={d}")
            partial[d] = (covered.bit_length(), value.bit_length())
    require(partial.keys() == portions.keys(), "partial contributions missing")
    if largest is not None:
        d = {2617: 654, 10501: 875, 12391: 2065}[p]
        require(phi[d] % largest == 0, f"largest input does not divide Phi_{d}(2)")
        if p == 12391:
            known = 12391 * 161071 * 107429561 * 34612315434702943134556428791471
            require(known * largest == phi[d], "371-digit quotient mismatch")
    require(product == 3*f//2, "cyclotomic contributions do not reproduce 3F/2")
    return full, partial, missing


def verify_short(n, powers):
    selected, previous = minimal_even(n, powers)
    f, cofactor = split(n, selected)
    residues = check_discriminant(f, cofactor, 5)
    require(residues[2] == 3, "short certificate residue")
    check_witnesses(n, dict.fromkeys(selected, 3))
    margin = (f**3).bit_length() - n.bit_length()
    prior = (previous**3).bit_length() - n.bit_length()
    print(f"  discriminant selection: {len(selected)} primes, a=3, F: {f.bit_length()} bits, {len(str(f))} digits")
    print(f"  bit-length difference {margin}, previous {prior}, (r, u, D) mod 5 = {residues}")


def verify(p, cert, also_seven=False):
    n = (2**p + 1) // 3
    require(cert["number"] == f"W_{p}" and cert["formula"] == f"(2^{p} + 1) / 3",
            "Wagstaff identity mismatch")
    require(cert["result"] == "PRIME", "missing primality claim")
    require(cert["bits"] == n.bit_length() and cert["digits"] == len(str(n)), "N size")
    witnesses = {}
    for key, a in cert["witnesses"].items():
        require(re.fullmatch(r"[1-9][0-9]*", key), "noncanonical prime key")
        witnesses[int(key)] = a
    primes = sorted(witnesses)
    require(cert["factor_provenance"].keys() == cert["witnesses"].keys(), "provenance keys")

    powers = prime_powers(n, primes)
    f, r = split(n, powers)
    require(cert["factored_part"] == dict(bits=f.bit_length(), digits=len(str(f)),
                                         num_primes=len(primes)), "F data")
    require(cert["unfactored_part"] == dict(bits=r.bit_length(), digits=len(str(r))), "R data")
    margin = (f**3).bit_length() - n.bit_length()
    hypothesis = cert["bls_hypothesis"]
    require(hypothesis["satisfied"] is True and hypothesis["exact_margin_bits"] == margin,
            "BLS margin")
    residues = check_discriminant(f, r, 11)
    # The v1 verifier used R=tF+s. Compare the two exact integers for
    # archived inputs only: t need not be even for a shorter certificate.
    t, s = divmod(r, f)
    u, rem = divmod(r, 2*f)
    require(s*s - 4*t == rem*rem - 8*u, "archived discriminants disagree")
    require(residues == CASES[p][1], "unexpected residues mod 11")
    require(cert["discriminant_sign"] == "non-square", "discriminant status")
    require(cert["aprcl_certification"]["num_certified"] == len(primes), "APR-CL count")
    aprcl(primes)
    check_witnesses(n, witnesses)
    if also_seven:
        check_witnesses(n, dict.fromkeys(primes, 7))
        print("  a=7 also valid for all archived primes")
    verify_short(n, powers)
    aux = cert["chebyshev_condition_ii"]
    require(aux["verified"] is True and aux["exponent_bits"] == ((n+1)//2).bit_length(),
            "Chua metadata")
    require(chua(n), "Chua congruence failed")

    full, partial, missing = coverage(p, f, max(primes))
    cyclo = cert["cyclotomic_decomposition"]
    count = len(full) + len(partial) + len(missing)
    require(cyclo["num_divisors"] == count + 1, "divisor count")
    if "num_factored" in cyclo:
        require(cyclo["num_factored"] == len(full), "cyclotomic count")
    print(f"  archive: F: {f.bit_length()} bits, {len(str(f))} digits, largest q: {len(str(max(primes)))} digits")
    print(f"  F^3 > N, bit-length difference {margin}, (r, u, D) mod 11 = {residues}")
    print(f"  (s, t, Delta) mod 11 = {(s%11, t%11, (s*s-4*t)%11)}")
    print(f"  Phi (d>1): full {len(full)}/{count}, partial (bits) {partial}, absent {missing}")
    print(f"OK W_{p}: PRIME by BLS, {len(primes)} APR-CL checks, archived and discriminant witnesses, Chua verified")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", nargs="*", type=Path)
    parser.add_argument("--also-seven", action="store_true", help="also test base 7 on the full lists")
    args = parser.parse_args()
    paths = args.certificates or [DATA / f"bls_certificate_w{p}.json" for p in CASES]
    for path in paths:
        try:
            p, cert, digest = read_certificate(path)
            print(f"W_{p} canonical SHA-256 {digest}", flush=True)
            verify(p, cert, args.also_seven)
        except (OSError, ValueError, subprocess.SubprocessError, RecursionError) as error:
            print(f"FAIL {path}: {error}", file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
