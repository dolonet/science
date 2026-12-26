"""Regression tests. Run with python3 -B scripts/test_verify_bls.py, also under -O."""

import json
import math
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

import verify_bls as bls


class ArithmeticTests(unittest.TestCase):
    def test_v1_counterexample(self):
        # The printed v1 formula used N=mF+s+1. Here it reports a negative
        # discriminant on a composite satisfying the remaining hypotheses.
        n = 19 * 73
        self.assertEqual(n, 1387)
        powers = bls.prime_powers(n, [2, 3])
        f, cofactor = bls.split(n, powers)
        self.assertEqual((f, cofactor), (18, 77))
        bls.check_witnesses(n, {2: 18, 3: 2})
        m, s = divmod(n-1, f)
        self.assertEqual(s*s - 8*m, -616)
        u, r = divmod(cofactor, 2*f)
        self.assertEqual(r*r - 8*u, 9)
        with self.assertRaisesRegex(ValueError, "nonsquare"):
            bls.check_discriminant(f, cofactor, 11)

    def test_exact_threshold(self):
        # Same bit length, strict inequality.
        n = 571
        f, r = bls.split(n, bls.prime_powers(n, [2, 5]))
        self.assertEqual((f, r), (10, 57))
        self.assertEqual((f**3).bit_length(), n.bit_length())
        with self.assertRaisesRegex(ValueError, "even F"):
            bls.split(n, {2: 2})
        with self.assertRaisesRegex(ValueError, "even F"):
            bls.split(n, {3: 3, 5: 5})
        with self.assertRaisesRegex(ValueError, "invalid split"):
            bls.split(37, {2: 2, 3: 9})

    def test_bad_divisors(self):
        for keys in ([1], [0], [-1], [2, 2], [7]):
            with self.subTest(keys=keys), self.assertRaises(ValueError):
                bls.prime_powers(61, keys)

    def test_largest_powers_not_largest_primes(self):
        n = 2 * 81 * 7 * 11 + 1
        powers = bls.prime_powers(n, [2, 3, 7, 11])
        self.assertEqual(bls.minimal_even(n, powers), ({2: 2, 3: 81}, 2))
        with self.assertRaises(ValueError):
            bls.minimal_even(n, {2: 2, 11: 11})

    def test_quotient_powers_against_direct_modular_powers(self):
        primes = [2, 3, 5, 7, 11, 13, 17]
        for k in range(1, len(primes)+1):
            keys = primes[:k]
            product = math.prod(keys)
            expected = {q: pow(3, product//q, 143) for q in keys}
            self.assertEqual(dict(bls.quotient_powers(3, keys, 143)), expected)

    def test_bad_witnesses(self):
        for n, witnesses, message in [(15, {2: 2}, "Fermat"), (13, {2: 4}, "gcd"),
                                      (13, {2: True}, "invalid witness"), (13, {}, "empty")]:
            with self.subTest(n=n), self.assertRaisesRegex(ValueError, message):
                bls.check_witnesses(n, witnesses)

    def test_chua(self):
        self.assertTrue(bls.chua(11))
        self.assertFalse(bls.chua(7))


class TrustTests(unittest.TestCase):
    def test_aprcl_even_under_python_optimization(self):
        bls.aprcl([2, 3, 11])
        with self.assertRaisesRegex(ValueError, "q=9"):
            bls.aprcl([2, 9, 11])

    def test_gp_must_complete_cleanly(self):
        for code, out, err in [(1, "1", ""), (0, "1", "error"), (0, "", ""),
                               (0, "1\n1", ""), (0, "01", "")]:
            result = subprocess.CompletedProcess("gp", code, out, err)
            with self.subTest(result=result), patch("subprocess.run", return_value=result):
                with self.assertRaises(ValueError):
                    bls.aprcl([2])

    def test_canonical_identity_and_duplicate_keys(self):
        path = bls.DATA / "bls_certificate_w2617.json"
        p, cert, digest = bls.read_certificate(path)
        # Reordering and whitespace preserve the canonical digest.
        with patch.object(Path, "read_text", return_value=json.dumps(cert, sort_keys=True)):
            self.assertEqual(bls.read_certificate(path), (p, cert, digest))
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                bls.read_certificate(bls.DATA / "bls_certificate_w10501.json")
        cert["witnesses"]["2"] = 1
        with patch.object(Path, "read_text", return_value=json.dumps(cert)):
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                bls.read_certificate(path)
        duplicate = '{"witnesses":{"2":2,"2":3}}'
        with patch.object(Path, "read_text", return_value=duplicate):
            with self.assertRaisesRegex(ValueError, "duplicate JSON key"):
                bls.read_certificate(path)


class ArchiveTests(unittest.TestCase):
    def test_short_certificates(self):
        # Each row gives the prefix size, two bit-length differences and
        # (r,u,D) mod 5. The APR-CL replay of all primes runs in verify_bls.py.
        expected = {
            2617: (17, 2, -21, (3, 2, 3)),
            10501: (30, 87, -26, (2, 2, 3)),
            12391: (16, 116, -73, (3, 2, 3)),
        }
        for p, row in expected.items():
            with self.subTest(p=p):
                _, cert, _ = bls.read_certificate(bls.DATA / f"bls_certificate_w{p}.json")
                n = (2**p + 1) // 3
                powers = bls.prime_powers(n, map(int, cert["witnesses"]))
                selected, previous = bls.minimal_even(n, powers)
                f, cofactor = bls.split(n, selected)
                residues = bls.check_discriminant(f, cofactor, 5)
                margin = (f**3).bit_length() - n.bit_length()
                prior = (previous**3).bit_length() - n.bit_length()
                self.assertEqual((len(selected), margin, prior, residues), row)
                bls.check_witnesses(n, dict.fromkeys(selected, 3))
                if p == 12391:
                    t, s = divmod(cofactor, f)
                    self.assertEqual(t % 2, 1)
                    self.assertEqual((s*s - 4*t) % 5, 4)

    def test_cyclotomic_coverage(self):
        expected = {
            2617: (12, {}, [872, 1308, 2616]),
            10501: (43, {3500: (49, 1201), 10500: (40, 2400)}, [2625, 5250]),
            12391: (27, {}, [413, 4130, 6195, 12390]),
        }
        for p, row in expected.items():
            with self.subTest(p=p):
                _, cert, _ = bls.read_certificate(bls.DATA / f"bls_certificate_w{p}.json")
                n = (2**p + 1) // 3
                f, cofactor = bls.split(n, bls.prime_powers(n, map(int, cert["witnesses"])))
                self.assertEqual(bls.check_discriminant(f, cofactor, 11), bls.CASES[p][1])
                largest = max(map(int, cert["witnesses"]))
                full, partial, missing = bls.coverage(p, f, largest)
                with self.assertRaisesRegex(ValueError, "largest input"):
                    bls.coverage(p, f, 2 * largest)
                self.assertEqual((len(full), partial, missing), row)


if __name__ == "__main__":
    unittest.main()
