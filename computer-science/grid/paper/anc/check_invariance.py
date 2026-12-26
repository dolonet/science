"""White templates. Compare the structure theorem directly with truth tables."""
from collections import defaultdict, Counter
from itertools import product, combinations
from math import prod
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_differences import transform


def subsets(pts):
    for k in range(1, len(pts)+1):
        yield from combinations(pts, k)


def minus(x, y):
    return tuple(i-j for i, j in zip(x,y))


def normalize(pts):
    lo = tuple(map(min, zip(*pts)))
    return tuple(minus(x,lo) for x in pts), lo


def rectangle_test(B,T,shape):
    steps = tuple(a-max(col) for a,col in zip(shape, zip(*B)))
    if any(n%p for n,p in zip(shape,steps)):
        return False
    if tuple(product(*(range(0,n,p) for n,p in zip(shape,steps)))) != B:
        return False
    J = [i for i in range(len(shape)) if steps[i] == shape[i]]
    S = {tuple(t[i] for i in J) for t in T}
    return (len(T) == len(S)*prod(p for p,n in zip(steps,shape) if p<n)
            and all(min(col)==0 and max(col)==shape[i]-1 for i,col in zip(J,zip(*S))))


def count_white(shape, rows):
    """Sum over sets of axes with a one-layer mask, via box counts."""
    tau = [sum(n%j==0 for j in range(1,n+1)) for n in shape]
    return sum(row[0]*prod(k-1 for k,a in zip(tau,box) if a==1 and k>1)
               for box,row in rows if all(a in (1,n) for a,n in zip(box,shape)))


def check(X, shape=None):
    n = len(X)
    index = {x:i for i,x in enumerate(X)}
    by_shape = defaultdict(list)
    for Y in subsets(X):
        B,v = normalize(Y)
        mask = sum(1<<index[y] for y in Y)
        by_shape[B].append((v,mask))
    pairs = [(entries[0][1],m) for entries in by_shape.values() for _,m in entries[1:]]
    all_inputs = (1<<(1<<n))-1
    # Bit j of white[i] says whether image j is white at i.
    white = [all_inputs//((1<<(1<<i))+1) for i in range(n)]
    seen = set()
    tested = 0
    for B,entries in by_shape.items():
        terms = []
        for v,m in entries:
            y = all_inputs
            for i in range(n):
                if m>>i&1:
                    y &= white[i]
            terms.append((v,m,y))
        for sub in subsets(terms):
            tested += 1
            f = 0
            for _,_,y in sub:
                f |= y
            invariant = all(((f>>a)^(f>>b))&1 == 0 for a,b in pairs)
            T = tuple(sorted(v for v,_,_ in sub))
            if shape:
                assert invariant == rectangle_test(B,T,shape), (X,B,T)
            if invariant:
                key = normalize(T)[0]
                assert key not in seen
                seen.add(key)
                union = 0
                for _,mask,_ in sub:
                    assert not union & mask
                    union |= mask
                z_union = 0
                for _,mask in by_shape[key]:
                    z_union |= mask
                assert z_union == union
                assert (len(T)==1) == (len(B)==n)
    h = len(seen)
    assert sum(len(v)==1 for v in by_shape.values()) <= h <= len(by_shape)
    if n>=2:
        b = n-max(Counter(minus(x,y) for x in X for y in X if x!=y).values())
        assert (2**n-h)*2**b <= (b*b+3*b+4)*2**n
    if shape:
        rows = list(transform(shape))
        assert h == count_white(shape,rows)
        if all(a<=2 for a in shape):
            assert h == sum(counts[0] for _,counts in rows)
    return tested,h


def asymptotics():
    beta = Fraction(2,3)
    for d in range(4,11):
        for N in (2,3):
            shape = (N,) + (2,)*(d-1)
            n,t = prod(shape),2**(d-1)
            rows = list(transform(shape))
            h = count_white(shape,rows)
            g = sum(x[2] for _,x in rows)
            r = sum(x[1]*(2**prod(a-b+1 for a,b in zip(shape,box))-1) for box,x in rows)
            g1 = dict(rows)[shape][2]
            s3 = sum(Fraction(1,3**(n//a)) for a in shape)
            sb = sum(beta**(n//a) for a in shape)
            w = r-3**n+1
            conditional = Fraction(g-g1+h-1,w)
            movable = Fraction(g-g1+h-1,r-g1-1)
            target = Fraction(1,2) if N==2 else 1
            target_m = beta**t/(2*d) if N==2 else s3/(2*sb)
            if d>=9:
                for ratio in (conditional/target,movable/target_m,
                              (Fraction(w,3**n)-2*beta**n)/s3):
                    assert abs(ratio-1)<Fraction(1,1000)
    print('Conditional probabilities and additive correction checked on two sequences of boxes.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    X = tuple(product(range(3),repeat=2))
    results = [check(Y) for Y in subsets(X)]
    print('Subwindows of the 3 by 3 square:', len(results), 'searches:', sum(x for x,_ in results))
    boxes = [(i,) for i in range(1,13)]+[(1,2,3),(2,2),(2,3),(3,3),(2,4),(2,5),(2,6),
                                        (3,4),(2,2,2),(2,2,3)]
    for box in boxes:
        print(box, *check(tuple(product(*map(range,box))),box))
    asymptotics()
