"""Deterministic checks for §§3–6 and Appendix A.

Run with python3 -IB check_extensions.py (Python 3.10+).
Only the printed decimal approximations use floating point.
"""
from collections import defaultdict, deque
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, gcd, prod


def unite(items):
    result = 0
    for item in items:
        result |= item
    return result


def nonempty_unions(sets):
    found = {0}
    for item in sets:
        found |= {x | item for x in found}
    return found - {0}


def subtract(point, origin):
    return tuple(x - y for x, y in zip(point, origin))


def window(cells):
    """Compare actual search truth tables with the formulas for arbitrary windows."""
    n = len(cells)
    all_masks = (1 << n) - 1
    patterns, images, shifts = defaultdict(list), defaultdict(int), defaultdict(set)
    for mask in range(1, all_masks + 1):
        placed = [p for i, p in enumerate(cells) if mask >> i & 1]
        low = tuple(map(min, zip(*placed)))
        norm = frozenset(subtract(p, low) for p in placed)
        shifts[norm].add(low)
        images[norm] |= 1 << mask
        black = mask
        while True:
            colours = frozenset(subtract(p, low) for i, p in enumerate(cells)
                                if black >> i & 1)
            table = sum(1 << e for e in range(1 << n) if e & mask == black)
            patterns[norm, colours].append(table)
            if not black:
                break
            black = (black - 1) & mask
    full = {unite(v) for v in patterns.values()}
    searches = set().union(*(nonempty_unions(v) for v in patterns.values()))
    whole = {table for table in searches if not table & 1
             and all(table & orbit in (0, orbit) for orbit in images.values())}
    assert whole <= full
    assert len(full) == sum(2**len(d) for d in shifts)
    assert len(searches) == sum((1 << len(d)) * ((1 << len(v)) - 1)
                                for d, v in shifts.items())
    g = 0
    for c, allowed in shifts.items():
        z = set.intersection(*({subtract(x, v) for x in cells} for v in allowed))
        assert c <= z
        g += 1 << (len(z) - len(c))
    assert len(whole) == g
    return searches, full, patterns


def ring(n):
    limit = (1 << n) - 1
    by_orbit = set()
    searches, full = set(), set()
    for a in range(1, limit + 1):
        placements = [((a << j) | (a >> (n - j))) & limit for j in range(n)]
        by_orbit.add(frozenset(placements))
        tests = [sum(1 << e for e in range(limit + 1) if e & b == b)
                 for b in placements]
        searches.update(nonempty_unions(tests))
        full.add(unite(tests))
    assert len(searches) == sum(2**len(orbit)-1 for orbit in by_orbit)
    assert n*len(full) == sum(2**gcd(n, j)-1 for j in range(n))


def cover_cost(rules):
    distance = {0: 0}
    todo = deque([0])
    while todo:
        state = todo.popleft()
        for rule in rules:
            new = state | rule
            if new not in distance:
                distance[new] = distance[state] + 1
                todo.append(new)
    return distance


def check_cover(n, searches, patterns):
    costs = cover_cost(searches)
    assert len(costs) == 1 << (1 << n)
    for target, optimum in costs.items():
        enlarged = {unite(table for table in group if not table & ~target)
                    for group in patterns.values()}
        assert optimum == cover_cost(enlarged)[target]
        if len({e.bit_count() for e in range(1 << n) if target >> e & 1}) <= 1:
            assert optimum == target.bit_count()


def check_endpoints(n):
    """Compare all three dictionary optima with Min-DNF on the interior cells."""
    terms = set()
    for assignment in product((0, 1, None), repeat=n):
        terms.add(sum(1 << x for x in range(1 << n)
                      if all(v is None or v == (x >> i) & 1
                             for i, v in enumerate(assignment))))
    # The all-free term is true, including on the empty interior.
    assert len(terms) == 3**n
    dnf = cover_cost(terms)
    assert len(dnf) == 1 << (1 << n)

    def pinned(table):
        return sum(1 << ((1 << (n+1)) | (x << 1) | 1)
                   for x in range(1 << n) if table >> x & 1)

    row, full, patterns = window([(i,) for i in range(n+2)])
    patches = {unite(group) for (mask, _), group in patterns.items()
               if len(mask) == max(p[0] for p in mask) + 1}
    legal = pinned((1 << (1 << n))-1)
    # Any rule in a disjunction for a pinned target must imply both endpoints.
    # Enumerate its possible truth tables independently for each rule class.
    for rules in (row, full):
        allowed = {rule for rule in rules if not rule & ~legal}
        assert allowed == {pinned(term) for term in terms}
        distance = cover_cost(allowed)
        for table, count in dnf.items():
            assert distance[pinned(table)] == count
    allowed = {rule for rule in patches if not rule & ~legal}
    assert allowed == {pinned(1 << x) for x in range(1 << n)}
    distance = cover_cost(allowed)
    for table in dnf:
        assert distance[pinned(table)] == table.bit_count()
    return len(dnf)


def check_reduction(n, searches, full):
    """Try every function on the n-4 old variables in the reduction."""
    m = (1 << (n - 4))
    for phi in range(1 << m):
        # x1 at bit 0, z at 1, u at 2, old variables at 3,...,n-2, xn at n-1.
        table = 0
        for e in range(1 << n):
            old = (e >> 3) & (m - 1)
            if e & 1 and e >> (n-1) and (phi >> old & 1 or not e & 2 or e & 4):
                table |= 1 << e
        assert (table in searches) == (table in full) == (phi == (1 << m)-1)


def passes_filter(n, table):
    """The uniform-input pretest, stopping just before the final comparison."""
    def value(x):
        return table >> x & 1
    top = (1 << n)-1
    if value(0) and value(top):
        return False
    if value(0) or value(top):
        for x in range(2, top-1, 2):
            if value(x) == value(top) and value(x+1) == value(0):
                return False
        return True
    bits = [1 << i for i in range(n)]
    a = next((b for b in bits if value(b)), None)
    c = next((b for b in bits if value(top ^ b)), None)
    if a is None or c is None:
        return True
    return (sum(1-value(a | b) for b in bits if b != a) <= 1 and
            sum(1-value(top ^ c ^ b) for b in bits if b != c) <= 1)


def mean_reads(n):
    """Exact mean over all tables, charging a cached fallback for unread entries."""
    size = 1 << n
    pairs = size//2 - 2
    survival = F(3, 4)**pairs
    # Conditional on exactly one positive endpoint. Include both endpoint reads.
    one = 2 + 8*(1-survival) + 2*survival
    # Conditional on both endpoints zero. Each layer stops at its first one.
    times = [(j, True, F(1, 1 << j)) for j in range(1, n+1)]
    times.append((n, False, F(1, size)))
    # In a list of length n-1, reach position j+1 with at most one prior zero.
    delay = sum(F(j+1, 1 << j) for j in range(n-1))
    passed = F(n, 1 << (n-1))
    zero = 0
    for (j, found_j, p), (k, found_k, q) in product(times, repeat=2):
        cost = size
        if found_j and found_k:
            cost = 2+j+k + delay*(1+passed) + passed**2*(size-2-j-k-2*(n-1))
        zero += cost*p*q
    assert one <= 11 and zero <= 20
    return (2+2*one+zero)/4


@cache
def counts(h):
    """Three face counts via inclusion and exclusion over the axes."""
    volume = prod(h)
    limits = tuple(min(2, a) for a in h)
    x = y = z = 0
    for e in product(*(range(k+1) for k in limits)):
        v = prod(p-q for p, q in zip(h, e))
        c = (-1)**sum(e) * prod(comb(p, q) for p, q in zip(limits, e))
        x += c << v
        y += c * 3**v
        z += c * 3**v * 2**(volume-v)
    return x, y, z


def rectangle(sides):
    sides = sorted(sides, reverse=True)
    d, size, longest = len(sides), prod(sides), sides[0]
    t = size//longest
    beta, lam, mu = F(2, 3), F(1, 2**t), F(1, 3**t)
    c = 4
    whole = patches = full = all_r = good = axis = 0
    full_sections = reduced_patches = mixed_shifts = 0
    for h in product(*(range(1, n+1) for n in sides)):
        v, a, g = counts(tuple(sorted(h)))
        other = prod(n-k+1 for n, k in zip(sides[1:], h[1:]))
        w = longest-h[0]+1
        whole += v
        patch_count = 2**prod(h)
        patches += patch_count
        if other == 1:
            full_sections += patch_count
        else:
            reduced_patches += patch_count
        full += a
        all_r += a*(2**(w*other)-1)
        good += g
        # For a fixed transverse vector, any nonempty subset of w
        # longitudinal shifts is possible. Count the remaining sets separately.
        same_vector = other*(2**w-1)
        axis += a*same_vector
        mixed_shifts += a*(2**(w*other)-1-same_vector)
    assert -F(1, 2**longest) <= F(whole, 2**size)-(1-lam) <= 0
    assert -F(1, 3**longest) <= F(full, 3**size)-(1-mu) <= 0
    main = (1-mu)/(1-2*mu)
    u, r = lam**longest/(1-lam), main*(2*mu)**longest
    # Check the two finite sums and both remainders without floating point.
    E_i, E_r = F(reduced_patches, 2**size), F(mixed_shifts, 3**size)
    assert F(full_sections, 2**size) == (1-lam**longest)/(1-lam)
    # In the dual sum a set of span k uses both endpoints. For k=1
    # these coincide. Count all nonempty assignments of template colours.
    dual_axis = sum((1 if k == 1 else 2**(k-2)) * (3**(t*(longest-k+1))-1)
                    for k in range(1, longest+1))
    assert axis == dual_axis
    assert F(axis, 3**size) == (1-mu)*(1-(2*mu)**longest)/(1-2*mu) == main-r
    assert patches == full_sections + reduced_patches
    assert all_r == axis + mixed_shifts
    assert 0 <= E_i < c*beta**longest and 0 <= E_r < c*beta**longest
    assert (E_i == 0) == (E_r == 0) == (t == 1)
    if longest < t:
        # The full box here is the whole grid, not just its cross-section.
        proper_patches = patches - 2**size
        proper_searches = all_r - counts(tuple(sorted(sides)))[1]
        assert F(proper_patches, 2**size) <= 2*size*beta**t
        assert F(proper_searches, 3**size) <= 2*size*beta**t
    i_err, r_err = F(patches, 2**size)-1/(1-lam), F(all_r, 3**size)-main
    assert (i_err, r_err) == (E_i-u, E_r-r)
    if t == 1:
        assert i_err == -u and r_err == -r
    else:
        assert 0 < i_err <= c*beta**longest-u
        assert 0 < r_err <= c*beta**longest-r
        assert all_r-axis >= 2*(2**longest-1)**2
    rho = beta**t
    end_layers = ((1-rho)**2 * (1-mu**(longest-1))/(1-mu)
                  + (1-rho)*mu**(longest-1))
    assert 0 <= end_layers - F(good, 3**size) <= 2*beta**longest
    assert end_layers - (1-rho)**2/(1-mu) == (1-rho)*(rho-mu)*mu**(longest-1)/(1-mu)
    limit = (1-rho)**2 * (1-2*mu)/(1-mu)**2
    assert abs(F(good, 3**size)-(1-rho)**2/(1-mu)) <= 2*beta**longest
    if d == 2 and sides[0] == sides[1] and longest >= 2:
        # Additional finite comparison of the square approximation.
        bound = F(3, 2**(longest+1)) + F(longest**2+3, 2)*beta**(longest-1)
        for y in (full, all_r):
            assert abs((1-F(good, y))/(4*beta**longest)-1) <= bound
    return i_err, r_err, F(good, all_r), limit


def main():
    for cells in [((0,), (2,), (3,), (6,)),
                  ((0, 0), (0, 1), (1, 0)),
                  ((0, 1), (1, 0), (1, 1), (2, 0), (2, 1)),
                  tuple(x for x in product(range(3), repeat=2) if x != (1, 1))]:
        searches, full, _ = window(cells)
        print(f"Window {cells}  R={len(searches)}  S={len(full)}")
    totals = covered = positive = 0
    for n in range(1, 8):
        ring(n)
        searches, full, patterns = window([(i,) for i in range(n)])
        if n <= 3:
            check_cover(n, searches, patterns)
            covered += 1 << (1 << n)
        if n >= 4:
            check_reduction(n, searches, full)
            totals += 1 << (1 << (n-4))
        if n >= 5:
            assert all(passes_filter(n, table) for table in searches)
            positive += len(searches)
    print("Cyclic all-black searches, lengths 1 through 7")
    sizes = [check_endpoints(n) for n in range(5)]
    assert sizes == [2, 4, 16, 256, 65536]
    print("Proposition 17, interior sizes 0 to 4, full searches, arbitrary searches and patches:", *sizes,
          "total", sum(sizes))
    print("Cover targets", covered, "DNF reduction cases", totals,
          "positive row tables surviving the pretest", positive)
    for n in range(5, 13):
        print(f"Mean reads, n={n}: {float(mean_reads(n)):.6f}")
    shapes = {s for d in range(1, 5) for s in combinations_with_replacement(range(1, 6), d)}
    shapes.update((k, k) for k in range(6, 33))
    for s in sorted(shapes):
        rectangle(s)
    print("Other rectangular shapes checked", len(shapes))
    print("Screen   eta_i           eta_r           g/r          Gamma(t)")
    for sides in ((8, 2), (16, 2), (32, 2), (32, 3), (64, 3), (128, 2, 3), (128, 17)):
        i, r, ratio, gamma = map(float, rectangle(sides))
        print(f"{'x'.join(map(str, sides)):<8} {i:.2e}       {r:.2e}       {ratio:.6f}     {gamma:.6f}")


if __name__ == '__main__':
    main()
