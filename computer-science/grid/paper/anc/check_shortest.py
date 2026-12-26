"""Count minimum-term DNFs by direct implicant enumeration on small windows."""
from collections import Counter, defaultdict
from functools import cache
from itertools import product, combinations
from math import comb
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_invariance import normalize, subsets


@cache
def acyclic(n):
    """Count labelled DAGs by arcs, using inclusion-exclusion on the sources."""
    if not n:
        return {0:1}
    a = Counter()
    for k in range(1,n+1):
        for i,b in acyclic(n-k).items():
            for j in range(k*(n-k)+1):
                a[i+j] += (-1)**(k+1)*comb(n,k)*comb(k*(n-k),j)*b
    return dict(a)


@cache
def all_terms(n):
    result = []
    # Enumerate each conjunction of positive, negative and omitted literals.
    for pattern in product((-1,0,1), repeat=n):
        a,b = (sum(1<<j for j,x in enumerate(pattern) if x==c) for c in (1,0))
        truth = sum(1<<y for y in range(1<<n) if (y&a)==a and not (y&b))
        result.append((truth, (a|b).bit_count()))
    return result


@cache
def check(n, masks):
    m = masks[0].bit_count()
    k = len(masks)
    f = sum(1<<y for y in range(1<<n) if any((z&y)==z for z in masks))
    witnesses = sum(1<<z for z in masks)
    choices = defaultdict(list)
    for truth, size in all_terms(n):
        if truth & ~f:
            continue
        hits = truth & witnesses
        assert hits.bit_count() <= 1
        if hits:
            choices[hits].append((truth,size-m))
    assert len(choices)==k
    # Each k-term cover contains exactly one implicant per witness.
    dp = {(0,0):1}
    groups = list(choices.values())
    for r,terms in enumerate(groups,1):
        possible = 0
        for group in groups[r:]:
            for bits,_ in group:
                possible |= bits
        needed = f & ~possible
        new = Counter()
        for (covered,i),count in dp.items():
            for mask,extra in terms:
                if needed & ~(covered|mask) == 0:
                    new[covered|mask,i+extra] += count
        dp = new
    counts = {i:c for (covered,i),c in dp.items() if covered==f}
    edges = sum((x&~y).bit_count()==1 for x,y in combinations(masks,2))
    expected = acyclic(k) if m==1 else {i:comb(edges,i)*2**i for i in range(edges+1)}
    assert counts==expected, (n,masks,counts,expected)


def window(X):
    shapes = defaultdict(list)
    count = Counter()
    index = {x:i for i,x in enumerate(X)}
    for copy in subsets(X):
        B,_ = normalize(copy)
        shapes[B].append(sum(1<<index[p] for p in copy))
    for D,placements in shapes.items():
        for masks in subsets(placements):
            check(len(X),tuple(sorted(masks)))
            count[len(D)==1] += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    square = tuple(product(range(3),repeat=2))
    counts = Counter()
    for n in range(1,7):
        counts.update(window(tuple((j,) for j in range(n))))
        for X in combinations(square,n):
            counts.update(window(X))
    print('Singleton masks:',counts[True], 'other masks:',counts[False])
    print('Distinct placement lists:',check.cache_info().currsize)
    print('DAG totals:',*[sum(acyclic(n).values()) for n in range(1,7)])
