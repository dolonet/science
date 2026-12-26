"""Finite tests of the loss bounds, conditional estimates and DNF reductions."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_differences import samples

BETA = Fraction(2, 3)


def delta(x, y):
    return tuple(a-b for a, b in zip(x, y))


def window(X):
    """Compare counts by masks with the encoding by prefixes of X."""
    X = sorted(X)
    n = len(X)
    origin = (0,) * len(X[0])
    shifts = {x: {delta(y, x) for y in X} for x in X}
    # Enumerate shapes by subsets of X; normalization here uses lexicographic min.
    copies = Counter()
    for size in range(1, n+1):
        for shape in combinations(X, size):
            copies[tuple(delta(y, shape[0]) for y in shape)] += 1
    r = g = dual = 0
    encodings = set()
    for C, count in copies.items():
        r += 2**len(C) * (2**count-1)
        dual += 3**count - 1
        # Independently find all absolute positions of a normalized figure.
        starts = [x for x in X if all(c in shifts[x] for c in C)]
        assert len(starts) == count
        Z = set.intersection(*(shifts[x] for x in starts))
        g += 2**(len(Z)-len(C))
        # Regard C as a shift set and starts as its available template cells.
        loss = n-count
        key = tuple(tuple(a+b for a, b in zip(starts[0], c)) for c in C)
        assert set(key) <= set(X[:loss+1]) and key not in encodings
        encodings.add(key)
    overlap = Counter(delta(x, y) for x in X for y in X if x != y)
    assert origin not in overlap
    b = n-max(overlap.values())
    assert r == dual and r >= 3**n
    assert Fraction(r-3**n+1, 3**n) <= 4*BETA**b
    assert (Fraction(4,3)*BETA**b-Fraction(1, 3**n))/(1+4*BETA**b) <= Fraction(r-g, r)
    assert Fraction(r-g, r) <= (b*b+5*b+16)*BETA**b
    return n, b, r-g


def windows():
    for grid in ([(i,) for i in range(10)], list(product(range(3), repeat=2))):
        count = 0
        for size in range(2, len(grid)+1):
            for X in combinations(grid, size):
                window(X)
                count += 1
        print('Windows in', len(grid), 'cells:', count)
    for m in range(2, 7):
        X = [tuple(a*int(i == j) for j in range(m))
             for i in range(m) for a in [-1, 1]]
        n, b, bad = window(X)
        assert b == n-2 and bad >= n*(n-2)//2 * 2**(n-2)
    print('Opposite unit vectors in dimensions 2 through 6 verified.')


    for m in range(4, 8):
        line = [(x,) for x in range(m)] + [(m*2**j,) for j in range(1, m)]
        n, b, bad = window(line)
        assert n == 2*m-1 and b == m
    for m in range(2, 7):
        line = [(s*5**i,) for i in range(m) for s in (-1, 1)]
        n, b, bad = window(line)
        assert b == n-2 and bad >= n*(n-2)//2 * 2**(n-2)
    print('Both families of examples on the line verified for small m.')


def rectangles():
    for q in range(3, 11):
        for N in (2, 3):
            shape = (N,) + (2,)*(q-1)
            n = prod(shape)
            s3 = sum(Fraction(1, 3**(n//a)) for a in shape)
            sb = sum(BETA**(n//a) for a in shape)
            _, movable, multiple, _ = samples(shape)
            relative1 = movable * 2*sb/s3
            relative2 = multiple * (s3+2*BETA**n)/s3
            if q >= 9:
                for ratio in (relative1, relative2):
                    assert abs(ratio-1) < Fraction(1, 1000)
    print('Both conditional estimates checked on [2]^d and [3] x [2]^(d-1), d = 3,...,10.')


# In an implication (lhs,rhs), the lhs is a conjunction and the rhs a disjunction.
# Variable names s,t are distinguished. The cell r is fresh.
def guard(internal, implications, p, q):
    row = ['s', *internal, 'r', 't']
    cells = {v: 1 << i for i,v in enumerate(row)}
    terms = [(('t',), ())] + [((v,), ('s',)) for v in row[1:]]
    terms += [(('s',), ('r',))] + implications
    assert all(len(L) <= p and len(R) <= q and len(L)+len(R) <= 3 for L,R in terms)
    def bits(group):
        return sum(cells[v] for v in set(group))
    dnf = [(bits(L), bits(R)) for L,R in terms]
    def f(x):
        return any(x & a == a and x & b == 0 for a,b in dnf)
    end = 1 << len(row)
    assert not f(0) and all(f(v) for v in cells.values()) and f(end-1)
    rejected = [x for x in range(1, end) if not f(x)]
    assert all(x << 1 < end and f(x << 1) for x in rejected)
    return not rejected


def graphs():
    nodes = ('s','a','b','t')
    edges = [(x,y) for x in nodes for y in nodes if x != y]
    for mask in range(1 << len(edges)):
        selected = [e for j,e in enumerate(edges) if (mask >> j) & 1]
        reachable = {'s'}
        for _ in nodes:
            reachable |= {b for a,b in selected if a in reachable}
        test = guard(['a','b'], [((a,), (b,)) for a,b in selected], 1, 1)
        assert test == ('t' in reachable)
    print('All 4096 directed graphs on four labelled vertices verified.')


def circuits():
    def dual(group):
        return tuple({'s': 't', 't': 's'}.get(i, i) for i in group)
    def gate(a,b,c,is_and):
        if is_and:
            return [((a,b), (c,))]
        return [((a,), (c,)), ((b,), (c,))]
    checked = 0
    for A,B,first,second in product([0,1], repeat=4):
        for left,right in product('abc', repeat=2):
            values = {'a': A, 'b': B, 'c': (A & B if first else A | B)}
            result = (min if second else max)(values[left], values[right])
            rules = [(('s',), (v,)) for v in 'ab' if values[v]]
            rules += gate('a','b','c',first) + gate(left,right,'d',second)
            rules += [(('d',), ('t',))]
            assert guard('abcd', rules, 2, 1) == result
            assert guard('abcd', [(dual(R),dual(L)) for L,R in rules], 1, 2) == result
            checked += 1
    print(checked, 'monotone circuit instances checked in both polarities.')


def formulas():
    variables = 'abc'
    triples = list(product((False, True), repeat=3))
    for mask in range(256):
        clauses = [c for i,c in enumerate(triples) if mask >> i & 1]
        satisfiable = any(all(any(x == c for x,c in zip(word,clause))
                              for clause in clauses) for word in triples)
        internal, rules = list(variables), []
        for clause in clauses:
            L = tuple(v for v,sign in zip(variables,clause) if not sign)
            R = tuple(v for v,sign in zip(variables,clause) if sign)
            if L and R:
                rules.append((L,R))
            elif R:
                internal.append('y')
                rules.extend([(('s',), ('a','y')), (('y',), ('b','c'))])
            else:
                internal.append('z')
                rules.extend([(('a','b'), ('z',)), (('z','c'), ('t',))])
        assert guard(internal, rules, 2, 2) == (not satisfiable)
    print('All 256 subsets of the eight signed three-variable clauses verified.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    windows()
    rectangles()
    graphs()
    circuits()
    formulas()
