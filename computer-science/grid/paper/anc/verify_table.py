"""Cross-check recognition with a separate packed truth-table implementation."""
from itertools import product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from verify_positive import searches


def packed_matches(n, placements):
    """Return one word of match flags per block of input values."""
    low_bits = n.bit_length() - 1
    block_size = 1 << low_bits
    low_mask = block_size - 1
    result = [0] * ((1 << n) // block_size)
    for mask, ones in placements:
        low_fixed, low_ones = mask & low_mask, ones & low_mask
        high_fixed, high_ones = mask >> low_bits, ones >> low_bits
        word = 0
        for low_value in range(block_size):
            if low_value & low_fixed == low_ones:
                word |= 1 << low_value
        for block in range(len(result)):
            if block & high_fixed == high_ones:
                result[block] |= word
    return result


def reconstruct(shape, answers):
    cells = tuple(product(*(range(1, side + 1) for side in shape)))
    n = len(cells)
    index = {x: j for j, x in enumerate(cells)}
    full = (1 << n) - 1
    size = 1 << n
    block_size = 1 << (n.bit_length() - 1)
    weights = [0] * size
    cached = [0] * (size // block_size)
    low_weight, high_weight = n + 1, -1
    for word in range(size):
        if word:
            weights[word] = weights[word & (word - 1)] + 1
        if answers[word]:
            cached[word // block_size] |= 1 << (word % block_size)
            low_weight = min(low_weight, weights[word])
            high_weight = max(high_weight, weights[word])
    if high_weight < 0:
        return None

    def support(word):
        return frozenset(x for j, x in enumerate(cells) if (word >> j) & 1)

    black, white = [], []
    for word, weight in enumerate(weights):
        if not (cached[word // block_size] >> (word % block_size)) & 1:
            continue
        if weight == low_weight:
            black.append(support(word))
        if weight == high_weight:
            white.append(support(full ^ word))
        if len(black) > n or len(white) > n:
            return None

    if black == [frozenset()]:
        black *= len(white)
    elif white == [frozenset()]:
        white *= len(black)
    if len(black) != len(white):
        return None
    black.sort(key=lambda part: min(part, default=()))
    white.sort(key=lambda part: min(part, default=()))

    template, shifts, placements = None, [], []
    for ones, zeros in zip(black, white):
        prescribed = ones | zeros
        if not prescribed or (ones & zeros):
            return None
        shift = tuple(map(min, zip(*prescribed)))
        pair = tuple(frozenset(tuple(x - y for x, y in zip(cell, shift))
                               for cell in colour) for colour in (ones, zeros))
        if (template is not None and pair != template) or shift in shifts:
            return None
        template = pair
        shifts.append(shift)
        black_mask = sum(1 << index[x] for x in ones)
        fixed_mask = sum(1 << index[x] for x in prescribed)
        placements.append((fixed_mask, black_mask))
    if packed_matches(n, placements) != cached:
        return None
    return (*template, frozenset(shifts))


def check(shape):
    cells = tuple(product(*(range(1, side + 1) for side in shape)))
    n = prod(shape)
    supports = [frozenset(x for j, x in enumerate(cells) if (word >> j) & 1)
                for word in range(1 << n)]
    expected = {}
    for record, accepted, _ in searches(frozenset(cells), supports):
        answers = tuple(support in accepted for support in supports)
        assert answers not in expected
        expected[answers] = record
    count = 0
    for bits in range(1 << (1 << n)):
        answers = tuple(bool((bits >> j) & 1) for j in range(1 << n))
        actual = reconstruct(shape, answers)
        assert actual == expected.get(answers), (shape, bits, actual)
        count += 1
    print(shape, count, len(expected))


def check_corner_lower_bound(shape):
    """Reject every one-bit change in the corner detector's truth table."""
    n = prod(shape)
    assert n >= 3
    answers = [bool(word & 1) for word in range(1 << n)]
    assert reconstruct(shape, answers) is not None
    for word in range(1 << n):
        answers[word] = not answers[word]
        assert reconstruct(shape, answers) is None, (shape, word)
        answers[word] = not answers[word]
    print(shape, len(answers), "one-bit changes of the corner detector rejected")


def check_examples():
    """Check the displayed separations and the two losses of information."""
    def from_words(words):
        return [f"{i:03b}" in words for i in range(8)]

    def extremes(answers):
        accepted = [i for i, value in enumerate(answers) if value]
        weights = [i.bit_count() for i in accepted]
        low = {i for i, w in zip(accepted, weights) if w == min(weights)}
        high = {i for i, w in zip(accepted, weights) if w == max(weights)}
        return low, high

    any_black = [i != 0 for i in range(8)]
    odd = [i.bit_count() % 2 == 1 for i in range(8)]
    assert extremes(any_black) == extremes(odd) == ({1, 2, 4}, {7})
    assert any_black[6] and not odd[6]
    assert reconstruct((3,), any_black) is not None
    assert reconstruct((3,), odd) is None

    accepted = {"100", "101", "110", "111"}
    first = from_words(accepted)
    second = from_words(accepted | {"011"})
    assert extremes(first) == extremes(second) == ({4}, {7})
    assert not first[3] and second[3]
    assert reconstruct((3,), first) is not None
    assert reconstruct((3,), second) is None

    assert reconstruct((2,), [False, True, True, False]) is None
    assert reconstruct((2,), [True, False, False, False]) is not None
    print("Parity, dictionary, and class-separation examples verified.")


def check_single_read():
    """Detect repeated access even on negative instances."""
    class ReadOnce:
        def __init__(self, values):
            self.values = values
            self.read = set()

        def __getitem__(self, key):
            assert key not in self.read
            self.read.add(key)
            return self.values[key]

    for n in range(1, 5):
        size = 1 << n
        for one in range(-1, size):
            source = ReadOnce([j == one for j in range(size)])
            assert (reconstruct((n,), source) is not None) == (one >= 0)
            assert len(source.read) == size
    print("Every input position was read once on zero and singleton tables.")


def check_packed_blocks():
    """Compare multiple packed placements with direct bit tests."""
    from random import Random

    random = Random(67)
    for n in range(1, 13):
        b = 1 << (n.bit_length() - 1)
        for _ in range(25):
            placements = [(fixed, random.randrange(1 << n) & fixed)
                          for fixed in (random.randrange(1, 1 << n)
                                        for _ in range(random.randint(1, n)))]
            packed = packed_matches(n, placements)
            for x in range(1 << n):
                direct = any(x & fixed == ones for fixed, ones in placements)
                assert bool(packed[x // b] >> (x % b) & 1) == direct
    print("Packed and direct matching agree in 300 cases, with up to 12 input bits.")


def check_distinct_records_on_seven_cells():
    """Compare canonical records with distinct tables on the seven-cell row."""
    cells = tuple((j,) for j in range(1, 8))
    supports = [frozenset(cell for j, cell in enumerate(cells) if mask >> j & 1)
                for mask in range(128)]
    seen = set()
    count = 0
    for record, accepted, _ in searches(frozenset(cells), supports):
        table = tuple(support in accepted for support in supports)
        assert table not in seen
        assert reconstruct((7,), table) == record
        seen.add(table)
        count += 1
    assert count == len(seen) == 4118
    print(count, "canonical records and distinct tables on seven cells.")


if __name__ == '__main__':
    check_examples()
    check_single_read()
    check_packed_blocks()
    check_distinct_records_on_seven_cells()
    for shape in ((1,), (2,), (3,), (4,), (2, 2), (1, 3, 1)):
        check(shape)

    for shape in ((3,), (4,), (2, 2), (2, 3), (3, 3), (2, 2, 2)):
        check_corner_lower_bound(shape)
