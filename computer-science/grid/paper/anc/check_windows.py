"""Enumerate searches in finite windows and check the counts for a fixed black figure.

Generate the truth tables by grouping absolute placements according to the entire
coloured mask. Independently group accepted images by their sets of black cells
and test for membership in a union of translation classes.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod


def subtract(point, origin):
    return tuple(x-y for x, y in zip(point, origin))


def translate_back(points, origin):
    return frozenset(subtract(x, origin) for x in points)


def minimum(points):
    return tuple(map(min, zip(*points)))


def subsets(items):
    items = tuple(items)
    for k in range(1, len(items)+1):
        yield from combinations(items, k)


def placements(points):
    """Enumerate all nonempty sets of prescribed cells in absolute coordinates.

    A bit of a truth table is indexed by the binary word giving the image.
    The local condition is tested without using the number of feasible shifts.
    """
    n = len(points)
    by_mask = defaultdict(list)
    for letters in product((0, 1, 2), repeat=n):
        if not any(letters):
            continue
        black = frozenset(p for p, colour in zip(points, letters) if colour == 1)
        white = frozenset(p for p, colour in zip(points, letters) if colour == 2)
        origin = minimum(black | white)
        key = translate_back(black, origin), translate_back(white, origin)
        fixed = sum(1 << i for i, colour in enumerate(letters) if colour)
        ones = sum(1 << i for i, colour in enumerate(letters) if colour == 1)
        table = sum(1 << x for x in range(1 << n) if x & fixed == ones)
        by_mask[key].append((table, black, white))
    return by_mask.values()


def check_window(window):
    points = tuple(sorted(window))
    n = len(points)
    # Index the images in each nonempty translation class by the position
    # of their black support. The coordinatewise minimum need not be a cell.
    orbits = defaultdict(dict)
    for image in range(1, 1 << n):
        support = [p for i, p in enumerate(points) if image >> i & 1]
        origin = minimum(support)
        C = translate_back(support, origin)
        orbits[C][origin] = 1 << image
    classes = [sum(o.values()) for o in orbits.values()]
    movable_images = sum(sum(o.values()) for o in orbits.values() if len(o) >= 2)

    all_functions, good, movable, multiple = set(), set(), set(), set()
    by_figure, by_starts = Counter(), Counter()
    represented = Counter()
    for group in placements(points):
        for chosen in subsets(group):
            table = 0
            for local, _, _ in chosen:
                table |= local
            assert table not in all_functions
            all_functions.add(table)
            if not table & 1 and all(table & orbit in (0, orbit) for orbit in classes):
                good.add(table)
            if table & movable_images:
                movable.add(table)
            if len(chosen) >= 2:
                multiple.add(table)
            if table & 1:
                assert all(not A for _, A, _ in chosen)
                continue

            # Change from mask normalization to black-set normalization.
            # B may now contain negative offsets. Shifting by the minimum
            # of C union B must reconstruct each original placement.
            _, black, white = chosen[0]
            C = translate_back(black, minimum(black))
            B = translate_back(white, minimum(black))
            S = frozenset(minimum(A) for _, A, _ in chosen)
            assert len(S) == len(chosen)
            for _, A, placed_white in chosen:
                shift = minimum(A)
                assert translate_back(A, shift) == C
                assert translate_back(placed_white, shift) == B
                assert subtract(minimum(A | placed_white), shift) == minimum(C | B)
            U = orbits[C]
            assert S <= U.keys()
            assert (table in good) == (S == U.keys())
            assert (table in movable) == (len(U) >= 2)
            by_figure[C] += 1
            by_starts[C, S] += 1
            represented[C] += table in good

    # Compute b(X) by enumerating nonzero displacement vectors. Each ordered
    # pair contributes once to the size of the corresponding overlap.
    overlaps = Counter(subtract(p, q) for p in points for q in points if p != q)
    b = n - max(overlaps.values(), default=0)
    assert b > 0
    two_positions = 0
    for C, U in orbits.items():
        total = 0
        for positions in subsets(U):
            S = frozenset(positions)
            Z = frozenset.intersection(*(translate_back(points, v) for v in S))
            assert C <= Z
            count = 2**(len(Z) - len(C))
            assert by_starts[C, S] == count
            total += count
        full = frozenset.intersection(*(translate_back(points, v) for v in U))
        successes = 2**(len(full) - len(C))
        assert by_figure[C] == total and represented[C] == successes
        L = len(U)
        if L == 1:
            assert successes == total
            continue
        assert n - len(full) >= b
        lower = successes * (1 + L * 2**(n - len(full)))
        assert total >= lower
        assert (total == lower) == (L == 2)
        two_positions += L == 2

    assert len(all_functions - multiple) == 3**n - 1
    assert good & movable == good & multiple
    # Only the rule accepting the empty image alone lies outside both sets.
    assert all_functions - (good | movable) == {1}
    if n == 1:
        assert len(all_functions) == 2 and len(good) == 1
        assert not movable and not multiple
    else:
        assert multiple < movable
        white_at_zero = sum(1 << e for e in range(0, 1 << n, 2))
        assert white_at_zero in movable - multiple - good
        assert len(good & movable) * (1 + 2**(b + 1)) < len(movable)
        # The movable sample excludes exactly one failure of representation.
        assert len(movable) - len(good & movable) == len(all_functions) - len(good) - 1

    # Rectangles may have a nonzero origin. Check the rectangle formula by
    # counting full-box ternary labellings independently of the truth tables.
    sides = tuple(max(axis)-min(axis)+1 for axis in zip(*points))
    if prod(sides) == n:
        if n >= 2:
            assert b == n // max(sides)
        spanning = sum(2**(n-len(C)) for C in orbits
                       if tuple(max(axis)+1 for axis in zip(*C)) == sides)
        assert len(movable) == len(all_functions) - spanning - 1
        assert len(good & movable) == len(good) - spanning
    return (len(orbits), two_positions, len(all_functions), len(good),
            len(movable), len(movable & good), len(multiple))


def main():
    if not __debug__:
        raise RuntimeError('Run without -O so assertions are enabled.')
    grid = tuple(product(range(2), range(3)))
    results = [check_window(window) for window in subsets(grid)]
    assert len(results) == 63 and sum(row[2] for row in results) == 5330
    assert results[-1][2:] == (970, 200, 792, 23, 242)
    print('Counts: black figures, figures with two positions, searches, representable,')
    print('accepting a movable figure, representable in that sample, multiple shifts.')
    print('All 63 nonempty subwindows of 2 by 3:', *map(sum, zip(*results)))
    print('Full rectangle:', *results[-1])
    windows = {
        'Separated intervals': ((-3,), (-2,), (1,), (2,), (8,), (9,)),
        'Punctured square': tuple(p for p in product(range(3), repeat=2) if p != (1, 1)),
        'Two by two by two': tuple(product(range(2), repeat=3)),
        'Two by two by two without a corner': tuple(product(range(2), repeat=3))[1:],
    }
    for label, window in windows.items():
        print(label, *check_window(window))


if __name__ == '__main__':
    main()
