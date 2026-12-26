"""Check the first corrections on wide screens by integer counts."""
from fractions import Fraction
from functools import cache
from itertools import product, combinations_with_replacement
from math import comb, prod


@cache
def tight(box, alternatives):
    """Count ternary labellings meeting all faces, including coincident faces."""
    size = prod(box)
    choices = tuple(1 if side == 1 else 2 for side in box)
    result = 0
    for omit in product(*(range(k + 1) for k in choices)):
        sign = (-1)**sum(omit)
        coeff = prod(comb(k, e) for k, e in zip(choices, omit))
        left = prod(side - e for side, e in zip(box, omit))
        result += sign * coeff * 3**left * alternatives**(size - left)
    return result


def verify(shape):
    size, longest, d = prod(shape), max(shape), len(shape)
    t = size // longest
    full = partial = representable = 0
    one_layer = several = 0
    for h in product(*(range(1, n + 1) for n in shape)):
        k = tuple(n - s for n, s in zip(shape, h))
        volume, w = prod(h), prod(e + 1 for e in k)
        loss = size - volume
        assert w - 1 <= loss and loss * d >= t * sum(k)
        if sum(k) >= 2:
            assert loss * longest >= (2 * longest - 1) * t
        if sum(k) == 1:
            for side in h:
                assert (loss + volume // side) * longest >= (2 * longest - 1) * t
        count = tight(tuple(sorted(h)), 1)
        full += count
        partial += count * (2**w - 2)
        g = tight(tuple(sorted(h)), 2)
        representable += g
        several += count * (2**w - 1 - w)
        if sum(k) == 1:
            one_layer += g
            # Every face of this shortened box has at least t/2 cells.
            # Square the union bound to check odd values of t exactly.
            assert all(2*(volume//side) >= t for side in h)
            assert (3**volume - g)**2 * 3**t <= (2*d*3**volume)**2 * 2**t
    assert full == sum((-1)**sum(e) * 3**prod(n - k for n, k in zip(shape, e))
                       for e in product((0, 1), repeat=d))
    total = full + partial
    shared = representable - tight(tuple(sorted(shape)), 2)
    assert 0 <= shared <= d * 3**(size - t)
    assert several == total - 3**size + 1
    # Lower and upper bounds on the numerator shared by the two samples.
    layer_sum = sum(3**(size-size//side) for side in shape if side > 1)
    assert 0 <= one_layer <= shared <= several
    assert one_layer <= layer_sum
    assert (layer_sum-one_layer)**2 * 3**t <= (2*d*layer_sum)**2 * 2**t
    for i, n in enumerate(shape):
        for j, m in enumerate(shape):
            if i == j:
                union = (1 if n == 1 else 2) * size // n
            else:
                union = size // n + size // m - size // (n * m)
            assert union * longest >= (2 * longest - 1) * t
    if len(shape) == 2 and shape[0] == shape[1]:
        print(f"{longest:3} {(total-representable) * 3**t / (total * 4 * 2**t):.8f}"
              f" {partial * 3**t / (total * 4):.8f}")

    movable = total - tight(tuple(sorted(shape)), 2) - 1
    S3 = sum(Fraction(1, 3**(size//side)) for side in shape)
    Sb = sum(Fraction(2, 3)**(size//side) for side in shape)
    assert S3 <= Sb / 2**t
    return (Fraction(shared, 3**size) / S3, Fraction(movable, 3**size) / (2*Sb),
            Fraction(several, 3**size) / S3)


if __name__ == "__main__":
    shapes = {s for d in range(1, 5)
              for s in combinations_with_replacement(range(1, 6), d) if max(s) > 1}
    shapes.update((n, n) for n in (8, 12, 16, 24, 32))
    print("For squares, ratios of the exact proportions to the leading terms")
    print("  N nonrepresentable partial")
    for shape in sorted(shapes):
        verify(shape)
    print("Screen shapes checked:", len(shapes))
    print("Three-sample counts divided by their leading terms (fixed dimension)")
    print("Shape: shared numerator, movable sample, multiple-shift sample")
    for N in (4, 8, 16, 32):
        for shape in ((N-1, N), (1, N-1, N), (2, N-1, N)):
            print(shape, *(f"{float(x):.9g}" for x in verify(shape)))
