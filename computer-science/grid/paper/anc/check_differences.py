"""Compare differences with face sums and compute the three sampling probabilities."""
from fractions import Fraction
from itertools import product, combinations_with_replacement
from math import prod


def transform(grid):
    boxes=list(product(*(range(1,d+1) for d in grid)))
    n=prod(grid)
    a={}
    for h in boxes:
        k=prod(h)
        a[h]=(2**k-1,3**k-1,(3**k-2**k)*2**(n-k))
    for i in range(len(grid)):
        for h in reversed(boxes):
            x,y=[a.get(h[:i]+(h[i]-r,)+h[i+1:],(0,0,0)) for r in (1,2)]
            a[h]=tuple(c-2*u+v for c,u,v in zip(a[h],x,y))
    for h,(x,y,z) in a.items():
        scale=2**(n-prod(h))
        assert not z%scale
        yield h,(x,y,z//scale)


def faces(h):
    x=y=z=0
    k=prod(h)
    for code in product(*(range(1+min(2,i)) for i in h)):
        remaining=prod(d-e for d,e in zip(h,code))
        factor=(-1)**sum(code)*2**sum(d>1 and e==1 for d,e in zip(h,code))
        x+=factor*2**remaining
        y+=factor*3**remaining
        z+=factor*3**remaining*2**(k-remaining)
    return x,y,z


def samples(grid):
    """Count searches by mask box, separating the one-shift terms at each box."""
    n = prod(grid)
    r = a = g = dual = many = successes = 0
    for h, (binary, full, represented) in transform(grid):
        p = prod(length-side+1 for length, side in zip(grid, h))
        r += full * (2**p - 1)
        dual += binary * (3**p - 1)
        many += full * (2**p - 1 - p)
        a += full
        g += represented
        if h == grid:
            full_box = represented
        else:
            assert p >= 2
            successes += represented

    assert r == dual and many == r - 3**n + 1
    assert successes == g - full_box
    movable = r - full_box - 1
    assert 0 < successes <= many < movable < r
    p_all = Fraction(g, r)
    p_movable = Fraction(successes, movable)
    p_several = Fraction(successes, many)
    assert Fraction(movable, r) == Fraction(r-g-1, r) / (1-p_movable)
    assert p_movable * (1 + 2**(n//max(grid)+1)) < 1

    # Compare Pr(movable) with the fraction of failures of representation.
    comparison = Fraction(movable, r-g)
    if all(side == 2 for side in grid):
        assert successes <= (n-1) * 3**(n//2)
        assert many >= 2 * (2**n - 1 - n)
        assert r-a >= 2 * (2**n - 2)
        assert r-a-2*(2**n - 2) <= 9*n*3**(n//2)
    return p_all, p_movable, p_several, comparison


def display(p):
    # Avoid displaying values close to one as if they were exactly one.
    if 0 < abs(p-1) < Fraction(1, 10**8):
        sign = '+' if p > 1 else '-'
        return f'1{sign}{float(abs(p-1)):.7g}'
    return f'{float(p):.9g}'


def report(label, grid):
    probabilities = samples(grid)
    print(f'{label:<12} {prod(grid):4}', *map(display, probabilities))
    return probabilities


def main():
    grids=[g for q in range(1,5) for g in combinations_with_replacement(range(1,7),q) if prod(g)<=200]
    grids += [(2,)*q for q in range(5,9)]
    count=0
    for g in grids:
        for h,triple in transform(g):
            assert triple==faces(h)
            count+=1
    print(len(grids),'grids and',count,'boxes agree.')
    print('Grid, cells, P(representable), P(representable | movable),')
    print('P(representable | multiple shifts), P(movable)/P(not representable)')
    for q in range(2, 11):
        cube = report(f'cube d={q}', (2,)*q)
        if q % 2 == 0:
            side = 2**(q//2)
            square = report(f'square N={side}', (side, side))
            if q == 2:
                assert cube == square
    print('Binary cubes through dimension 10 verified.')


if __name__ == '__main__':
    main()
