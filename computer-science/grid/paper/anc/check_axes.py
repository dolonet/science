"""Independent check of the alphabet correspondence and missing-face events."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
assert __debug__
counts = Counter()


def points(x):
    return tuple(product(*(range(i) for i in x)))


def spans(cells, shape):
    return all(any(c[i]==0 for c in cells) and any(c[i]==l-1 for c in cells)
               for i,l in enumerate(shape))


def test(shape):
    # First axis is longest. Left side enumerates all masks in their own boxes
    # and all choices of one transverse vector with longitudinal shift sets.
    N, t = shape[0], prod(shape[1:])
    assert N == max(shape)
    encodings = set()
    for deficit in points(shape):
        h = tuple(i-j for i,j in zip(shape,deficit))
        box = points(h)
        for colours in product(range(3),repeat=prod(h)):
            active = [p for p,v in zip(box,colours) if v]
            if not spans(active,h):
                continue
            for b in points(tuple(j+1 for j in deficit[1:])):
                code = tuple((p[0],tuple(a+c for a,c in zip(p[1:],b)),v)
                             for p,v in zip(box,colours) if v)
                for q in range(1,1 << (deficit[0]+1)):
                    assert (code,q) not in encodings
                    encodings.add((code,q))
    # Right side enumerates words over complete slices and checks the inverse
    # by cancellation. An empty slice is one symbol.
    counts['keys'] += len(encodings)
    for L in range(1,N+1):
        box = points((L,)+shape[1:])
        for colours in product(range(3),repeat=prod(shape[1:])*L):
            code = tuple((p[0],p[1:],v) for p,v in zip(box,colours) if v)
            if code and code[0][0]==0 and code[-1][0]==L-1:
                for q in range(1,1 << (N-L+1)):
                    encodings.remove((code,q))
    assert not encodings
    # Screen labels used as normalized descriptions. Check both inclusions
    # individually, even when several faces coincide.
    faces = [(i,j) for i,side in enumerate(shape) for j in (0,side-1)]
    for colours in product(range(3),repeat=prod(shape)):
        counts['labels'] += 1
        support = [c for c,v in zip(box,colours) if v]
        black = [c for c,v in zip(box,colours) if v==2]
        misses = [(i,j) for i,j in faces if not any(c[i]==j for c in black)]
        h = tuple(max((c[i] for c in support),default=-1)+1 for i in range(len(shape)))
        representable = bool(black) and spans(black,h)
        assert not (not misses and not representable)
        if representable and misses:
            counts['exceptions'] += 1
            for i,j in misses:
                assert j>0 and not any(c[i]==j for c in support)
    counts['shapes'] += 1


def geometric(N):
    # Verify the polynomial identity after clearing 1-2*mu.
    v = [0]*(N+2)
    for j in range(N-1):
        for shift, scale in enumerate((1,-4,5,-2)):
            v[j+shift] += ((2 << j)-1)*scale
    for shift, scale in enumerate((1,-3,2)):
        v[N-1+shift] += ((1 << N)-1)*scale
    v[0] -= 1
    v[1] += 1
    v[N] += (1 << N)
    v[N+1] -= (1 << N)
    assert not any(v)
    counts['identities'] += 1


if __name__ == '__main__':
    for x in ((1,), (1,1,1), (3,), (2,1,1), (3,2), (3,1,2), (2,2,2),
              (2,2,1,2), (4,2,1,1), (4,1,1,2,1), (3,3)):
        test(x)
    for N in range(1,513):
        geometric(N)
    value = Fraction(3,2**33) + Fraction(1027,2)*Fraction(2,3)**31
    assert value < Fraction(1,500)
    print(sorted(counts.items()))
    print("square bound at 32", value, float(value))

