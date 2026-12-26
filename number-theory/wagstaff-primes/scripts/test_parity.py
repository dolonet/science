"""Regression tests for the printed certificates. Run normally and with python -O."""

import json
from math import prod
import subprocess
import unittest

import paper
import tables
from verify_bls import check_witnesses, unique_object


class ParityTests(unittest.TestCase):
    def test_published_rows_and_witnesses(self):
        rows = tables.lists()
        self.assertEqual(
            rows, json.loads(tables.JSON.read_text(), object_pairs_hook=unique_object)
        )
        self.assertEqual(
            [row["table"] for row in rows],
            [
                [2617, 15, 2591, 2616, 2629, 1],
                [10501, 28, 10399, 10500, 10514, 3],
                [12391, 15, 12358, 12390, 12540, 5],
            ],
        )
        for row in rows:
            p = row["p"]
            qs = list(map(int, row["primes"]))
            n = (2**p + 1) // 3
            f = 2 * p * prod(qs)
            with self.subTest(p=p):
                self.assertEqual(len(set(qs)) - len(set(qs) & {2, p}), len(qs))
                self.assertEqual((n - 1) % f, 0)
                c2, low = divmod(n, f * f)
                c1, unit = divmod(low, f)
                self.assertEqual(
                    (unit, c1 % 2, c2 % 2, (c1 * c1 - 4 * c2) % 8), (1, 1, 1, 5)
                )
                check_witnesses(n, dict.fromkeys(qs, 3))

    def test_rank_15_is_large_enough_but_even(self):
        case = tables.certificate(12391)
        first = list(map(int, case["primes"]))
        self.assertEqual(first.pop(), 1898685496465999273)
        f = 2 * 12391 * prod(first) * 9213624084535989031
        n = (2**12391 + 1) // 3
        self.assertGreater(f**3, n)
        self.assertEqual((n - 1) % f, 0)
        self.assertEqual(n // (f * f) % 2, 0)

    def test_primepages_prefixes_and_rows(self):
        main = tables.lists()
        short = tables.shorter_lists(main)
        self.assertEqual([d["table"] for d in short], [
            [10501, 26, 10274, 10500, 10533, 5],
            [12391, 13, 11929, 12390, 12540, 3],
        ])
        for row, old, size in zip(short, main[1:], [24, 12], strict=True):
            self.assertEqual(row["primes"], old["primes"][:size] + row["append"])
            qs = list(map(int, row["primes"]))
            n = (2**row["p"] + 1) // 3
            check_witnesses(n, dict.fromkeys(qs, 3))

    def test_printed_gp_rejects_bad_inputs(self):
        # The printed program with its five calls replaced by controls.
        body = paper.GP.read_text().split("print(check(")[0]
        controls = """
print(check(17,[5]))
print(check(11,[]))
print(check(10501,concat(L10501[1..24],S10501[25..25])))
print(check(12391,concat(L12391[1..12],[S12391[13]+1])))
print(check(17,[5,5]))
print(check(17,[2]))
print(check(17,[17]))
print(check(17,[7]))
print(check(17,[25]))
print(check(19,[3]))
L12391[15]=9213624084535989031;
print(check(12391,L12391))
"""
        run = subprocess.run(
            ["gp", "-fq", "-s", "134217728"],
            text=True,
            input=body + controls,
            capture_output=True,
            timeout=60,
        )
        self.assertEqual((run.returncode, run.stderr), (0, ""))
        self.assertEqual(
            [json.loads(s) for s in run.stdout.splitlines()],
            [[17, 1, 16, 16, 23, 1]] + [0] * 10,
        )

    def test_vector_extraction(self):
        records = tables.lists()
        text = paper.vectors(records)
        self.assertEqual(paper.extract(text), [row["primes"] for row in records])
        for bad in (
            text + text,
            text.replace("L10501", "L10502"),
            text.replace("5669", "56?69"),
        ):
            with self.assertRaises(ValueError):
                paper.extract(bad)


if __name__ == "__main__":
    unittest.main()
