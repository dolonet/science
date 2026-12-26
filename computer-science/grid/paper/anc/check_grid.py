"""Finite tests of recovery, invariance, movable figures and the DNF reduction.

Bit i of an image is its colour at cell i in lexicographic order. Bit e of a
truth table is the answer on image e. All coordinates in this program begin at 0.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import prod


def normalize(cells, mask, positive=0):
    """Translate a nonempty mask to the origin and retain the prescribed colours."""
    indices = [i for i in range(len(cells)) if mask >> i & 1]
    low = tuple(map(min, zip(*(cells[i] for i in indices))))
    return tuple((tuple(a - b for a, b in zip(cells[i], low)), positive >> i & 1)
                 for i in indices)


def finite(shape):
    """Count by successive differences. Compute r twice, grouping by either box."""
    n = prod(shape)
    boxes = list(product(*(range(1, side + 1) for side in shape)))

    def diff(values):
        for i in range(len(shape)):
            for h in reversed(boxes):
                def prev(k):
                    return values.get(h[:i] + (h[i] - k,) + h[i+1:], 0)
                values[h] += -2 * prev(1) + prev(2)
        return values

    H2 = diff({h: 2**prod(h) - 1 for h in boxes})
    H3 = diff({h: 3**prod(h) - 1 for h in boxes})
    scaled = diff({h: 3**prod(h) * 2**(n - prod(h)) - 2**n for h in boxes})
    G = {}
    for h in boxes:
        G[h], remainder = divmod(scaled[h], 2**(n - prod(h)))
        assert remainder == 0
    p = {h: prod(x-y+1 for x, y in zip(shape, h)) for h in boxes}
    r = sum(H3[h] * (2**p[h] - 1) for h in boxes)
    assert r == sum(H2[h] * (3**p[h] - 1) for h in boxes)
    v, i = sum(H2.values()), sum(2**prod(h) for h in boxes)
    a, g = sum(H3.values()), sum(G.values())
    if n >= 2:
        good = g - G[shape]
        movable = r - G[shape] - 1
        assert good * (2**(n // max(shape) + 1) + 1) < movable
        one_shift = sum(p[h] * 2**(n - prod(h)) * G[h] for h in boxes if h != shape)
        assert movable == one_shift + (2**n - 2) + (r - 3**n + 1)
    if len(shape) == 1:
        assert (v, i, a, r, g) == (
            2**(n-1), 2**(n+1)-2, 2*3**(n-1), 2*(3**n-2**n), (3**(n-1)+1)//2)
    return v, i, a, r, g, H2[shape], G[shape]


def optima(table, terms, weight):
    """Minimize the total weight of a cover, retaining up to two optimal DNFs."""
    choices = defaultdict(list)
    for pair, bits in terms.items():
        if bits & ~table:
            continue
        while bits:
            low = bits & -bits
            choices[low].append(pair)
            bits -= low

    @lru_cache(None)
    def visit(left):
        if not left:
            return 0, {frozenset()}
        best, ways = float("inf"), set()
        for k in choices[left & -left]:
            cost, family = visit(left & ~terms[k])
            cost += weight(k)
            if cost < best:
                best, ways = cost, set()
            if cost == best and len(ways) < 2:
                for cover in family:
                    ways.add(cover | {k})
                    if len(ways) >= 2:
                        break
        return best, ways

    return visit(table)


def recognize(shape, cells, table):
    """Reference implementation of the layer scans and depth-first test.

    The set of probed indices is for instrumentation only. The test itself
    never uses the contents of this set to decide which bit to read.
    """
    rejected = False, False, False
    n = len(cells)
    seen = set()

    def read(e):
        assert e not in seen
        seen.add(e)
        return table >> e & 1

    def layer(k):
        def generate(e, j, w):
            if w <= k <= w + n - j:
                if j == n:
                    yield e
                else:
                    yield from generate(e, j+1, w)
                    yield from generate(e | 1 << j, j+1, w+1)
        return generate(0, 0, 0)

    def scan(weights):
        for k in weights:
            family = []
            for e in layer(k):
                if read(e):
                    family.append(e)
                    if len(family) > n:
                        return k, None
            if family:
                return k, family
        return None, None

    m, low = scan(range(n+1))
    if not low:
        return rejected
    M, high = scan(range(n, m, -1))
    if M is None:
        M, high = m, low[:]
    if not high:
        return rejected
    high = [((1 << n)-1) ^ e for e in high]
    if low == [0]:
        low *= len(high)
    elif high == [0]:
        high *= len(low)
    if len(low) != len(high):
        return rejected

    def first(e):
        return e & -e

    for family in (low, high):
        if family[0] and len({first(e) for e in family}) != len(family):
            return rejected
    pairs = list(zip(sorted(low, key=first), sorted(high, key=first)))
    if any((a & b) or not (a | b) for a, b in pairs):
        return rejected
    if len({normalize(cells, a | b, a) for a, b in pairs}) != 1:
        return rejected
    if len(set(pairs)) != len(pairs):
        return rejected

    # Bit j of compatible[i][c] tells whether placement j permits colour c.
    compatible = [[sum(1 << j for j, pair in enumerate(pairs) if not (pair[c] >> i & 1))
                   for c in (0, 1)] for i in range(n)]

    def walk(e, i, w, viable):
        if i == n:
            return not m < w < M or read(e) == bool(viable)
        return (walk(e, i+1, w, viable & compatible[i][0])
                and walk(e | 1 << i, i+1, w+1, viable & compatible[i][1]))

    accepted = walk(0, 0, 0, (1 << len(pairs))-1)
    if not accepted:
        return rejected
    assert len(seen) == 1 << n
    # A full search uses all feasible shifts. A patch must also fill its box.
    a, b = pairs[0]
    coordinates = [cell for cell, _ in normalize(cells, a | b, a)]
    sides = tuple(max(axis)+1 for axis in zip(*coordinates))
    full = len(pairs) == prod(x-y+1 for x, y in zip(shape, sides))
    patch = full and prod(sides) == len(coordinates)
    return True, full, patch


def check(shape):
    """Construct truth tables directly without using the placement formula."""
    cells = list(product(*(range(k) for k in shape)))
    n = len(cells)
    m = 1 << n
    orbits = defaultdict(int)
    for i in range(1, m):
        orbits[normalize(cells, i)] |= 1 << i

    def invariant(f):
        return not f & 1 and all(f & o in (0, o) for o in orbits.values())

    movable = sum(o for o in orbits.values() if o.bit_count() > 1)
    groups = defaultdict(list)
    cubes = {}
    bits = [sum(1 << j for j in range(m) if j >> i & 1) for i in range(n)]
    for colours in product((0, 1, 2), repeat=n):
        a, b = [sum(1 << i for i, v in enumerate(colours) if v == c) for c in (1, 2)]
        if not a | b:
            continue
        f = (1 << m) - 1
        for i, c in enumerate(colours):
            if c:
                f &= bits[i] if c == 1 else ~bits[i]
        groups[normalize(cells, a | b, a)].append((a, b))
        cubes[a, b] = f

    R, S, I = set(), set(), set()
    mobile_total = mobile_good = represented = single = ambiguities = 0
    for placements in groups.values():
        a0, b0 = placements[0]
        mask = a0 | b0
        box = prod(max(z)-min(z)+1 for z in zip(*(cells[j] for j in range(n) if mask >> j & 1)))
        full = 0
        for k in placements:
            full |= cubes[k]
        S.add(full)
        if box == mask.bit_count():
            I.add(full)
        for W in range(1, len(placements)+1):
            for chosen in combinations(placements, W):
                f = 0
                for k in chosen:
                    f |= cubes[k]
                assert f not in R
                R.add(f)
                inv, mobile = invariant(f), bool(f & movable)
                mobile_total += mobile
                mobile_good += mobile and inv
                represented += inv
                single += W == 1
                assert inv == bool(a0 and W == len(placements)
                                   and W == orbits[normalize(cells, a0)].bit_count())
                # Opposite endpoint colours isolate one placement at a time.
                for a, b in chosen:
                    d = a | b
                    low, high = d & -d, 1 << (d.bit_length()-1)
                    e = a | ((low-1) if b & low else 0) | ((m-2*high) if b & high else 0)
                    assert sum((cubes[k] >> e) & 1 for k in chosen) == 1
                    assert all((f >> (e ^ (1 << j))) & 1 == 0 for j in range(n) if d >> j & 1)
                if n <= 4:
                    cost, ways = optima(f, cubes, lambda pair: (pair[0] | pair[1]).bit_count())
                    assert cost == W * mask.bit_count() and ways == {frozenset(chosen)}
                    cost, ways = optima(f, cubes, lambda pair: 1)
                    ambiguous = not (a0 and b0) and any(
                        ((a | b) & ~(c | d)).bit_count() == 1
                        for (a, b), (c, d) in combinations(chosen, 2))
                    assert cost == W and (len(ways) > 1) == ambiguous
                    ambiguities += ambiguous
    v, i, a, r, g, b, G = finite(shape)
    V = set(orbits.values())
    assert (len(V), len(I), len(S), len(R), represented, len(V & R)) == (v, i, a, r, g, b)
    assert single == 3**n - 1
    if n > 1:
        assert (mobile_total, mobile_good) == (r-G-1, g-G)
    if n <= 4:
        for f in range(1 << m):
            assert recognize(shape, cells, f) == (f in R, f in S, f in I)
        hist = Counter(''.join(str(int(x)) for x in (f in V, invariant(f), f in I, f in S, f in R))
                       for f in range(1 << m))
        keys = "11111 11000 01111 01011 01000 00111 00011 00001 00000".split()
        vals = [b, v-b, v-b, g-v, 2**v-v-g+b, i-v, a-g-i+v, r-a, 2**m-2**v-r+g]
        assert hist == Counter(dict(zip(keys, vals)))
    print(shape, 'v i a r g b =', v, i, a, r, g, b, 'movable good/total', mobile_good, mobile_total,
          'nonunique term minimum', ambiguities if n <= 4 else '-')
    return r


def width_three_terms(clauses):
    """Build the DNF for the reduction, one term per violated clause of Phi.

    Variables are ordered z, w, x1, x2, x3, the auxiliary variables, then u.
    Each pair (mask, required) specifies a conjunction of at most three literals.
    """
    z, w, u = 1, 2, 1 << (5 + len(clauses))
    terms = [(z | (1 << j), 1 << j) for j in range(1, 6 + len(clauses))]
    terms.extend([(z | w, z), (z | u, z | u)])
    for j, (a, b, c) in enumerate(clauses):
        y = 1 << (5 + j)
        terms.extend([(z | 4 | y, z | (a << 2)),
                      (y | 8 | 16, y | (b << 3) | (c << 4))])
    assert all(mask.bit_count() <= 3 and not (bits & ~mask) for mask, bits in terms)
    return terms


def reduction():
    """Test every subset of the eight 3-clauses on three distinct variables."""
    inputs = 0
    universe = list(product((0, 1), repeat=3))
    for mask in range(256):
        clauses = [c for i, c in enumerate(universe) if mask >> i & 1]
        size = 6 + len(clauses)
        terms = width_three_terms(clauses)

        def phi(word):
            z, w, *body, u = word
            x, y = body[:3], body[3:]
            if not z:
                return not any(word)
            if not w or u:
                return False
            for clause, aux in zip(clauses, y):
                a, b, c = [val ^ sign for val, sign in zip(x, clause)]
                if not ((a or aux) and ((not aux) or b or c)):
                    return False
            return True

        sat = any(all(any(a ^ b for a, b in zip(c, x)) for c in clauses) for x in universe)
        witness = False
        for word in product((0, 1), repeat=size):
            inputs += 1
            bits = sum(bit << j for j, bit in enumerate(word))
            hit = any(bits & mask == required for mask, required in terms)
            assert hit == (not phi(word))
            if sum(word) == 0:
                assert phi(word)
            if sum(word) in (1, size):
                assert not phi(word)
            if any(word) and phi(word):
                witness = True
                assert word[-1] == 0 and not phi((0,) + word[:-1])
        assert sat == witness
    assert inputs == 419904
    print('3-CNF tests: 256 formulas,', inputs, 'extended inputs')


def examples():
    def ok(p, x):
        return all(a == '*' or a == b for a, b in zip(p, x))

    def hit(p, x):
        return any(ok(p, x[i:]) for i in range(1+len(x)-len(p)))

    four = [''.join(x) for x in product('01', repeat=4)]
    tests = [lambda x: x in ('1010', '0101'), lambda x: hit('101', x), lambda x: hit('1*1', x)]
    assert [sum(t(x) for x in four) for t in tests] == [2, 4, 7]
    h = Counter(x.count('1') for x in product('01', repeat=6) if hit('1*10', x))
    assert [h[i] for i in range(7)] == [0, 0, 3, 8, 8, 3, 0]
    x = ['11001', '01100', '00110']
    assert [(i+1, j+1) for i in range(2) for j in range(3)
            if ok('1*0', x[i][j:]) and ok('*1*', x[i+1][j:])] == [(1, 1), (1, 2), (2, 2), (2, 3)]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so assertions are enabled.')
    examples()
    shapes = [(j,) for j in range(1, 10)] + [(2, 2), (2, 3), (2, 4), (3, 3), (2, 2, 2), (1, 2, 1, 2)]
    counts = [check(s) for s in shapes]
    probes = sum(1 << (1 << prod(s)) for s in shapes if prod(s) <= 4)
    dnf = sum(x for x, s in zip(counts, shapes) if prod(s) <= 4)
    assert (probes, sum(counts), dnf) == (196884, 96774, 400)
    print(probes, 'recognition tests')
    print(sum(counts), 'descriptions,', dnf, 'exact DNF tests')
    for d in range(1, 6):
        for s in product(range(1, 5), repeat=d):
            finite(s)
    print('1364 shapes passed duality and finite bound (where defined)')
    reduction()
    for N in [2, 3, 4, 5, 8, 12, 16, 24, 32]:
        v, i, a, r, g, b, G = finite((N, N))
        print('square', N, 'overall, movable, W>=2:', g/r, (g-G)/(r-G-1), (g-G)/(r-3**(N*N)+1))
    print('All checks passed')
