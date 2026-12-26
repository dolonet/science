"""Exhaustive tests of recovery from one positive image and of group queries.

Run python3 -IB verify_positive.py with Python 3.10 or later. Coordinates
start at zero. Each screen is finite and rectangular. A query returns just
whether the supplied black support is accepted. The initial positive image
does not cost a query. Repeated calls are charged each time.

For every positive image compare a two-sweep decoder (at most 3n-1
queries) and a suffix-bisection decoder (at most 2n-1+ceil(log2 n)).
Both return the normalized template and all allowed shifts. The optimized
decoder can skip white tests at offsets already black in its accepted
suffix, including after the colour switch.

The separate group experiment supplies the full minimum-weight layer and
the number of white requirements. Only templates with a black requirement
enter that experiment. The tests allow every nonempty subset of valid shifts.
"""

from collections import Counter
from itertools import combinations, product
from math import comb
from operator import add, sub


def subsets(sites):
    for k in range(len(sites) + 1):
        yield from map(frozenset, combinations(sites, k))


def lo(sites):
    """Coordinatewise minimum, which need not be a member of sites."""
    return tuple(map(min, zip(*sites)))


def shift(sites, v, op=add):
    return frozenset(tuple(map(op, x, v)) for x in sites)


def normalize(c, z, roots):
    delta = lo(c | z)
    return shift(c, delta, sub), shift(z, delta, sub), shift(roots, delta)


def offsets(screen, c, roots):
    return frozenset.intersection(*(shift(screen, r, sub) for r in roots)) - c


def test_image(c, roots, group):
    """Add a set of offsets all on one side of the first black site."""
    if max(group) < min(c):
        root = min(roots)
    else:
        assert min(group) > min(c)
        root = max(roots)
    return shift(c | group, root)


def suffix_boundary(positive, query):
    """Keep adjacent suffix lengths with answers 0 and 1, in that order.

    The empty support is already known to be negative. No monotonicity
    of the intermediate answers is assumed.
    """
    descending = sorted(positive, reverse=True)
    lower, upper = 0, len(positive)
    while upper - lower > 1:
        mid = (lower + upper) // 2
        if query(frozenset(descending[:mid])):
            upper = mid
        else:
            lower = mid
    return frozenset(descending[:upper])


def isolate(positive, query, fixed_first):
    """Return one translated black part, skipping any completed left sweep."""
    e = positive
    for endpoint in ((max,) if fixed_first else (min, max)):
        while len(e) > 1:
            smaller = e - {endpoint(e)}
            if not query(smaller):
                break
            e = smaller
    # The endpoints now force a single placement. Test every interior
    # black site against this same support, without altering the endpoints.
    return e - {x for x in sorted(e)[1:-1] if query(e - {x})}


def recover(screen, positive, ask, bisect=True):
    """The learner sees only the screen, one positive support and the oracle."""
    swap = ask(frozenset())

    def query(e):
        return ask(screen - e if swap else e)

    # Acceptance of the empty support forces the original black part
    # to be empty. In that case the complemented search has no white
    # requirements and its empty support is known to be negative.
    support = screen if swap else positive
    if bisect:
        support = suffix_boundary(support, query)
    a = isolate(support, query, bisect)
    root = lo(a)
    c = shift(a, root, sub)
    roots = {root}
    for r in sorted(screen - roots):
        candidate = shift(c, r)
        if candidate <= screen and query(candidate):
            roots.add(r)
    omega = offsets(screen, c, roots)
    z = set()
    if not swap:
        # With one mandatory first site, the suffix has a unique match. Its
        # black cells outside that copy of C cannot be prescribed white.
        skipped = shift(support, root, sub) if bisect else set()
        unknown = omega - skipped
        if bisect:
            assert len(unknown) <= len(screen) - len(support)
        for y in sorted(unknown):
            if not query(test_image(c, roots, {y})):
                z.add(y)
    black, white, shifts = normalize(c, z, roots)
    return (white, black, shifts) if swap else (black, white, shifts)


def bisect_one(candidates, first, hit):
    """Locate a white requirement among candidates known to contain one.

    With exactly one white requirement this also works across both sides.
    With several, it is used only inside a single block on one side.
    """
    while len(candidates) > 1:
        left = sorted(y for y in candidates if y < first)
        right = sorted(y for y in candidates if y > first)
        half = frozenset(max((left, right), key=len)[:len(candidates) // 2])
        candidates = half if hit(half) else candidates - half
    return next(iter(candidates))


def known_count(c, omega, b, hit):
    """Recover white offsets by one-sided group tests with known count b."""
    m = len(omega)
    if b == 0:
        return set()
    if b == m:
        return omega
    if b == 1:
        return {bisect_one(omega, min(c), hit)}
    width = (m + b - 1) // b
    found = set()
    for sign in (True, False):
        side = sorted(y for y in omega if (y < min(c)) == sign)
        for i in range(0, len(side), width):
            block = frozenset(side[i:i + width])
            while block and hit(block):
                y = bisect_one(block, min(c), hit)
                found.add(y)
                block = block - {y}
                if len(found) == b:
                    return found
    return found


def searches(screen, images):
    """Enumerate partial assignments as placed on the actual screen.

    A normalized template groups exactly the placements with the same
    signed shape. A union of their truth tables specifies a search.
    """
    templates = {}
    for word in product('10*', repeat=len(screen)):
        if all(bit == '*' for bit in word):
            continue
        a, b = (frozenset(x for x, bit in zip(sorted(screen), word) if bit == value)
                for value in '10')
        v = lo(a | b)
        key = (shift(a, v, sub), shift(b, v, sub))
        templates.setdefault(key, {})[v] = frozenset(
            e for e in images if a <= e and not e & b)
    for (a, b), placements in templates.items():
        for shifts in subsets(placements):
            if shifts:
                accepted = frozenset.union(*(placements[v] for v in shifts))
                yield (a, b, shifts), accepted, len(shifts) == len(placements)


def check_groups(screen, target, accepted, depths, stats):
    """Compare every one-sided test with the independently placed template."""
    a, b, _ = target
    weight = min(map(len, accepted))
    layer = frozenset(e for e in accepted if len(e) == weight)
    first = min(layer, key=min)
    c = shift(first, lo(first), sub)
    roots = frozenset(map(lo, layer))
    omega = offsets(screen, c, roots)
    actual = shift(b, lo(a), sub)
    m, count = len(omega), len(b)
    assert actual <= omega

    def hit(group):
        e = test_image(c, roots, group)
        assert e <= screen
        return e not in accepted

    for sign in (True, False):
        side = [y for y in omega if (y < min(c)) == sign]
        for group in subsets(side):
            if group:
                assert hit(group) == bool(group & actual)
                stats['group tests'] += 1

    calls = 0

    def ask(group):
        nonlocal calls
        calls += 1
        return hit(group)

    assert known_count(c, omega, count, ask) == actual
    if count in (0, m):
        assert calls == 0
    if count == 1:
        assert calls <= (m-1).bit_length()
        stats['single white'] += 1
    if count:
        width = (m + count - 1) // count
        assert calls <= count * (width-1).bit_length() + 2 * count + 1
    depths.setdefault((layer, m, count), []).append(calls)
    stats['known count'] += 1


def check(shape):
    screen = frozenset(product(*(range(n) for n in shape)))
    images = list(subsets(screen))
    n = len(screen)
    stats = Counter()
    depths = {}
    functions = set()
    maximum = [0, 0]
    limits = [3*n-1, 2*n-1+(n-1).bit_length()]
    for target, accepted, full in searches(screen, images):
        assert accepted and accepted not in functions
        functions.add(accepted)
        stats['searches'] += 1
        stats['all shifts'] += full
        if not target[1]:
            assert screen in accepted
            stats['all black'] += 1
        if target[0]:
            check_groups(screen, target, accepted, depths, stats)
        for positive in accepted:
            def ask(e):
                nonlocal calls
                assert e <= screen
                calls += 1
                return e in accepted

            for mode, name in enumerate(('sweep', 'bisection')):
                calls = 0
                result = recover(screen, positive, ask, bisect=bool(mode))
                assert result == target, (shape, target, positive, result)
                assert calls <= limits[mode], (shape, target, positive, calls)
                maximum[mode] = max(maximum[mode], calls)
                stats[name + ' queries'] += calls
            stats['positive examples'] += 1
            stats['full examples'] += full
            stats['colour swaps'] += not target[0]

    # Every nonempty conjunction of sites and every disjunction of at
    # least two sites accepts the same all-ones image. On a row count
    # all black-only templates by their span and allowed shift set.
    assert stats['all black'] >= 2**(n+1) - n - 2
    if len(shape) == 1:
        assert stats['all black'] == n * 2**(n-1)

    # For each layer and count, every b-subset of the m offsets occurs.
    # Count distinct targets and compare the worst depth with the binary
    # information bound. For b=1 the algorithm must attain this bound.
    for (_, m, b), lengths in depths.items():
        assert len(lengths) == comb(m, b)
        assert max(lengths) >= (len(lengths)-1).bit_length()
        if b == 1:
            assert max(lengths) == (m-1).bit_length()
            stats['single white layers'] += 1
    print(shape, dict(stats), 'max (sweep, bisection)', maximum, 'bounds', limits)
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run python3 -IB verify_positive.py with assertions enabled.')
    shapes = [(n,) for n in range(1, 7)] + [(2, 2), (2, 3), (2, 2, 2)]
    total = Counter()
    for shape in shapes:
        total.update(check(shape))
    assert total == {
        'searches': 10366, 'all shifts': 7766, 'all black': 1049,
        'positive examples': 247256, 'full examples': 70142, 'colour swaps': 81775,
        'sweep queries': 3167884, 'bisection queries': 2806578,
        'known count': 9317, 'group tests': 196482,
        'single white': 1967, 'single white layers': 714,
    }
    print(len(shapes), 'screens', dict(total))
