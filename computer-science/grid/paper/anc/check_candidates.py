"""Check the candidate reduction in Appendix E on all truth tables of six windows."""
from itertools import product


def placements(window):
    """Return each template's placement tests, encoded as sets of accepted rows."""
    index = {x: i for i, x in enumerate(window)}
    rows = range(1 << len(window))
    groups = set()
    for labels in product((None, 0, 1), repeat=len(window)):
        mask = [(x, c) for x, c in zip(window, labels) if c is not None]
        if not mask:
            continue
        anchor = mask[0][0]
        tests = []
        for image in window:
            delta = tuple(y - x for x, y in zip(anchor, image))
            moved = [(tuple(a + b for a, b in zip(x, delta)), c) for x, c in mask]
            if all(x in index for x, _ in moved):
                tests.append(sum(1 << row for row in rows
                                 if all(((row >> index[x]) & 1) == c for x, c in moved)))
        groups.add(tuple(sorted(tests)))
    return sorted(groups)


def verify(window):
    groups = placements(window)
    assert len(groups) <= 3**len(window) - 1
    all_rules, full_rules = set(), set()
    for tests in groups:
        unions = {0}
        for test in tests:
            unions.update({u | test for u in unions})
        all_rules.update(unions - {0})
        full_rules.add(max(unions))  # The complete union contains every subset union.

    tables = 1 << (1 << len(window))
    for positives in range(tables):
        reduced, reduced_full = set(), set()
        for tests in groups:
            cover = 0
            valid = True
            for test in tests:
                if test & ~positives:
                    valid = False
                else:
                    cover |= test
            if cover:
                reduced.add(cover)
            if valid:
                reduced_full.add(cover)
        assert reduced <= all_rules
        assert all(not (rule & ~positives) for rule in reduced)
        assert reduced_full == {u for u in full_rules if not (u & ~positives)}
        # A retained rule can replace each admissible rule without losing a row.
        for rule in all_rules:
            if not (rule & ~positives) and rule not in reduced:
                assert any(not (rule & ~r) for r in reduced)
    print(f'{window}: {len(groups)} templates, {len(all_rules)} searches, {tables} tables')
    return tables


if __name__ == '__main__':
    windows = [[(i,) for i in range(n)] for n in range(1, 5)]
    windows.extend([list(product(range(2), repeat=2)), [(0,), (1,), (3,), (4,)]])
    total = sum(verify(window) for window in windows)
    assert total == 196884
    print(f'Appendix E: verified candidate reduction on {total} window-table pairs.')
