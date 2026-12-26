"""Recompute the two tables and numerical examples in the supplied TeX source."""
from fractions import Fraction
from itertools import product
from math import isqrt, prod
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from check_extensions import rectangle
from check_grid import finite
from check_wide import tight


def clean(text):
    """Strip spacing and math delimiters from the tabular cells in main.tex."""
    for token in ('$', r'\(', r'\)', r'\,', r'\;', r'\!', '~', '{', '}'):
        text = text.replace(token, '')
    return ''.join(text.split())


def tables(source):
    blocks = re.findall(r'\\begin\{tabular\}.*?\\midrule(.*?)\\bottomrule', source, re.S)
    if len(blocks) != 2:
        raise ValueError(f'Expected two tables in main.tex, found {len(blocks)}')
    return [[[clean(cell) for cell in row.split('&')] for row in block.split(r'\\') if row.strip()]
            for block in blocks]


def compare(number, rows, expected):
    if len(rows) != len(expected):
        raise ValueError(f'Table {number} has {len(rows)} data rows, expected {len(expected)}')
    for j, (actual, wanted) in enumerate(zip(rows, expected), 1):
        wanted = [clean(str(item)) for item in wanted]
        if actual != wanted:
            raise ValueError(f'Table {number}, row {j}: expected {wanted}, found {actual}')
    print(f'Table {number} verified ({len(rows)} rows).')


def match(word):
    return word in {'1010', '0101'}, '101' in word, any(word[i] == word[i+2] == '1' for i in [0, 1])


def examples(rows):
    expected = []
    for word in ('1010', '1011', '1111', '1001'):
        expected.append([word, *('yes' if x else 'no' for x in match(word))])
    outcomes = [match(''.join(x)) for x in product('01', repeat=4)]
    totals = [sum(col) for col in zip(*outcomes)]
    assert totals == [2, 4, 7]
    expected.append([f'Accepted out of {len(outcomes)}', *totals])
    compare(1, rows, expected)
    print('Totals', totals)


def percent(x, places):
    """Round an exact fraction at the stated precision without using floating point."""
    scale = 10**places
    whole, part = divmod(round(100 * scale * x), scale)
    return f'{whole}.{part:0{places}d}' + r'\%'


def squares(rows):
    expected = []
    for side, places in [(3, 3), (4, 3), (8, 4), (16, 7)]:
        _, _, _, r, g, _, G = finite((side, side))
        all_searches = Fraction(g, r)
        movable = Fraction(g-G, r-G-1)
        several = Fraction(g-G, r-3**(side*side)+1)
        row = [fr'{side}\times{side}', percent(all_searches, 2),
               percent(movable, places), percent(several, 2)]
        expected.append(row)
        print(side, *(cell.replace('\\', '') for cell in row[1:]))
    if len(rows) != 5 or not rows[-1][0].lower().startswith('limit'):
        raise ValueError('Table 2 must end with the three limits.')
    expected.append([rows[-1][0], 1, 0, 1])
    compare(2, rows, expected)


def numerical_examples(source):
    v, i, a, r, g, b, G = finite((2, 3))
    assert (v, i, a, r, g, b, G) == (44, 98, 630, 970, 200, 32, 177)
    words = list(product('01', repeat=6))
    accepted = sum(any(w[j] == w[j+2] == '1' and w[j+3] == '0' for j in range(3)) for w in words)
    claims = [fr's_X={r}', fr'g_X={g}', f'g_{{X,1}}={G}', f'{accepted} of the {len(words)}']
    text = clean(source)
    numerator, denominator = g-G, r-G-1
    bound = 1 + 2**(2+1)
    assert numerator * bound < denominator
    for top, bottom in [(g, r), (numerator, denominator), (1, bound)]:
        forms = (f'{top}/{bottom}', fr'\frac{top}{bottom}')
        if not any(re.search(r'(?<![0-9])' + re.escape(x) + r'(?![0-9])', text) for x in forms):
            raise ValueError(f'Missing fraction {top}/{bottom} in main.tex')
    for claim in claims:
        if not re.search(r'(?<![0-9])' + re.escape(clean(claim)) + r'(?![0-9])', text):
            raise ValueError(f'Missing numerical claim in main.tex: {claim}')
    print('Two by three:', r, g, G, f'{numerator}/{denominator}. Six-cell example:', accepted, len(words))


def check_source(source):
    source = re.sub(r'(?<!\\)%[^\n]*', '', source)
    first, second = tables(source)
    examples(first)
    squares(second)
    intro = source.split(r'\label{sec:recovery}', 1)[0]
    percentages = re.findall(r'\d+(?:\.\d+)?\\%', intro)
    if percentages != second[3][1:]:
        raise ValueError('The introductory percentages disagree with the 16 by 16 row of Table 2.')
    numerical_examples(source)


def rectangles():
    print('N t eta_i eta_r eta_g ratio_g_over_r Gamma normalized_partial normalized_failure')
    for N in (16, 32, 64):
        for t in (2, isqrt(N), N):
            shape = (N, t)
            u, v, ratio, limit = rectangle(shape)
            size = N*t
            den = 3**size
            g = r = a = 0
            for x, y in product(range(1, N+1), range(1, t+1)):
                h = (x, y)
                f = tight(h, 1)
                g += tight(h, 2)
                a += f
                r += f*(2**((N-x+1)*(t-y+1))-1)
            assert Fraction(g, r) == ratio
            mu, rho = Fraction(1, 3**t), Fraction(2, 3)**t
            eta = Fraction(g, den)-(1-rho)**2/(1-mu)
            assert abs(eta) <= 2*Fraction(2, 3)**N
            assert Fraction(r, den)-(1-mu)/(1-2*mu) == v
            values = (u, v, eta, ratio, limit, Fraction(r-a, r)/(2*(mu+Fraction(1, 3**N))),
                      (1-ratio)/(2*(rho+Fraction(2, 3)**N)))
            print(N, t, *(f'{float(x):.6g}' for x in values))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so assertions are enabled.')
    tex = HERE.parent / 'main.tex'
    if not tex.is_file():
        raise SystemExit('Missing ../main.tex. Keep the TeX source alongside the ancillary directory.')
    check_source(tex.read_text(encoding='utf-8'))
    rectangles()
    print('Both tables and the numerical examples agree.')
