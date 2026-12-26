"""Finite test independent of the dual formula. Python 3.10+."""

from collections import Counter, defaultdict
from itertools import combinations, product
from fractions import Fraction


def minus(a, b):
    return tuple(x - y for x, y in zip(a, b))


def parts(points):
    for k in range(1, len(points) + 1):
        yield from combinations(points, k)


def test(X, display=False):
    n = len(X)
    r = max(Counter(minus(x, y) for x in X for y in X if x != y).values())
    ones = (1 << (1 << n)) - 1
    white = [ones // (1 + (1 << (1 << i))) for i in range(n)]
    masks = defaultdict(list)
    orbits = defaultdict(int)
    # Translation classes of images and possible absolute placements of each mask.
    for idx in parts(range(n)):
        shape = tuple(minus(X[i], X[idx[0]]) for i in idx)
        masks[shape].append(idx)
        orbits[shape] |= 1 << sum(1 << i for i in idx)
    movable = [v for v in orbits.values() if v.bit_count() > 1]
    total, inv, good = Counter(), Counter(), Counter()
    seen = set()
    for shape, placements in masks.items():
        for colours in product(range(2), repeat=len(shape)):
            tests = []
            for idx in placements:
                table = ones
                for i, c in zip(idx, colours):
                    table &= (ones ^ white[i]) if c else white[i]
                tests.append(table)
            for pick in parts(tests):
                f = 0
                for t in pick:
                    f |= t
                assert f not in seen
                seen.add(f)
                w = len(pick)
                total[w] += 1
                if all(f & block in (0, block) for block in movable):
                    inv[w] += 1
                    good[w] += int(not (f & 1))
    assert total[1] == 3**n - 1
    for sizes in parts(range(1, n + 1)):
        den = sum(total[k] for k in sizes)
        gap = sum(inv[k] - good[k] for k in sizes)
        assert den > 0 and 0 <= 2 * gap <= den
        assert (2 * gap == den) == (min(sizes) > r)
    if display:
        print(
            X,
            "overlap",
            r,
            "W=2",
            (inv[2] - good[2], total[2]),
            "W>=2",
            (sum(inv.values()) - sum(good.values()) - 1, len(seen) - total[1]),
        )
    # The overlap-sensitive bound for dictionary failure.
    assert 1 - Fraction(sum(good.values()), len(seen)) <= Fraction(
        9 * (n - r) * n, r
    ) * Fraction(2, 3) ** (n - r)
    return len(seen)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for row in [(0, 1, 2), (0, 1, 3)]:
        test(tuple((j,) for j in row), True)
    windows = [
        X
        for box in [(8,), (3, 3), (2, 2, 2)]
        for X in parts(tuple(product(*(range(n) for n in box))))
        if len(X) >= 2
    ]
    print(
        len(windows),
        "windows,",
        sum(test(X) for X in windows),
        "search functions counted within windows",
    )

    # A nonvacuous overlap refinement. Test the weighted single-position
    # union bound and the entire tail estimate on the first sharpness family.
    for m in range(20, 101):
        X = list(range(m)) + [m * 2**j for j in range(1, m)]
        n = len(X)
        multiplicities = Counter(a - b for a in X for b in X if a != b)
        r = max(multiplicities.values())
        b = n - r
        assert b == m
        beta = Fraction(2, 3)
        mass = sum(beta ** (n - u) for u in multiplicities.values()) + 4 * beta**b
        fine = 9 * Fraction(n * b, r) * beta**b
        assert mass <= fine < min(1, (b * b + 5 * b + 16) * beta**b)
    print("Nontrivial overlap bound on 81 interval-and-powers windows")
