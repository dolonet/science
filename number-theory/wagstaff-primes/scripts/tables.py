"""Derive the three lists, their size bounds and the numerical table from the archive."""

import json
from math import gcd, prod
from pathlib import Path
import re
from verify_bls import (
    CASES,
    DATA,
    prime_powers,
    read_certificate,
    require,
    unique_object,
)

ROOT = Path(__file__).resolve().parents[1]
TEX = ROOT / "paper/wagstaff_primes_v2.0.tex"
JSON = DATA / "parity.json"


def certificate(p):
    _, data, _ = read_certificate(DATA / f"bls_certificate_w{p}.json")
    n = (2**p + 1) // 3
    powers = prime_powers(n, map(int, data["witnesses"]))
    eligible = sorted(powers.keys() - {p, 2}, key=powers.get, reverse=True)
    b = 2 * p
    prefix = []
    for q in eligible:
        if (b * powers[q]) ** 3 > n:
            break
        prefix.append(q)
        b *= powers[q]
    require(b**3 < n, "prefix bound")
    for j in range(len(prefix), len(eligible)):
        q = eligible[j]
        f = b * powers[q]
        require(f**3 > n, "no suitable final factor")
        if (n // (f * f)) % 2:
            break
    else:
        raise ValueError("no odd leading digit")
    qs = prefix + [q]
    require(all(powers[r] == r for r in qs), "expected exponent one")
    require(f == 2 * p * prod(qs) and (n - 1) % f == 0, "F")
    require(
        2 * p * prod(sorted((powers[r] for r in eligible), reverse=True)[: len(qs) - 1])
        == b,
        "maximal prefix",
    )
    require(gcd(f, (n - 1) // f) == 1 and n % 8 == 3, "cofactor")
    if p == 10501:
        require((f // p) ** 3 < n, "example in introduction")
    if p == 12391:
        bypassed = eligible[len(prefix)]
        require(
            bypassed == 9213624084535989031 and q == 1898685496465999273,
            "rank 15 and 16",
        )
        require(
            n // ((b * powers[bypassed]) ** 2) % 2 == 0,
            "expected an even quotient before substitution",
        )
    c2 = n // (f * f)
    require(c2 == (n - 1) // (f * f) and c2 % 2, "c2")
    row = [p, len(qs), (b**3).bit_length(), n.bit_length(), (f**3).bit_length(), c2 % 8]
    return {
        "p": p,
        "primes": [str(q) for q in qs],
        "table": row,
        "eligible_count": len(eligible),
        "final_rank": j + 1,
    }


def lists():
    return [certificate(p) for p in CASES]


def shorter_lists(records):
    """Keep the indicated prefixes and append fully printed PrimePages entries."""
    data = json.loads((DATA / "primepages.json").read_text(), object_pairs_hook=unique_object)
    require([d["p"] for d in data] == [10501, 12391], "PrimePages cases")
    original = {d["p"]: d["primes"] for d in records}
    for row in data:
        p, take, extra = row["p"], row["take"], row["append"]
        require(type(take) is int and 0 < take < len(original[p]), "prefix length")
        require(extra and all(re.fullmatch(r"[1-9][0-9]*", q) for q in extra), "new entries")
        _, archived, _ = read_certificate(DATA / f"bls_certificate_w{p}.json")
        require(set(extra).isdisjoint(archived["witnesses"]), "expected new candidates")
        row["primes"] = original[p][:take] + extra
        qs = list(map(int, row["primes"]))
        require(len(set(qs)) == len(qs) < len(original[p]), "shorter list")
        n = (2**p + 1) // 3
        f = 2 * p * prod(qs)
        b = f // qs[-1]
        require((n - 1) % f == 0 and n < f**3 and n // f**2 % 2, "short certificate")
        require(row["table"] == [
            p, len(qs), (b**3).bit_length(), n.bit_length(), (f**3).bit_length(), n // f**2 % 8
        ], "short row")
    return data


def check_table(tex, records):
    body = tex.split(r"\midrule")[1].split(r"\bottomrule")[0]
    rows = [
        [int(v.strip()) for v in x.split("&")] for x in body.split(r"\\") if x.strip()
    ]
    require(rows == [d["table"] for d in records], "printed table")
    require(
        [(r["eligible_count"], r["final_rank"]) for r in records]
        == [(21, 15), (101, 28), (59, 16)],
        "rank",
    )
    require(sum(len(r["primes"]) for r in records) == 58, "list length")
    require(len({q for d in records for q in d["primes"]}) == 58, "unexpected overlap")


if __name__ == "__main__":
    records = lists()
    check_table(TEX.read_text(), records)
    require(
        json.loads(JSON.read_text(), object_pairs_hook=unique_object) == records,
        "saved certificate data",
    )
    for d in records:
        print(d["table"], "eligible", d["eligible_count"], "last rank", d["final_rank"])
    for d in shorter_lists(records):
        print(d["table"], "with entries from", d["source"])
