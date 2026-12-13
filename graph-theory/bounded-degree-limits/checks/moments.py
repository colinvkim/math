"""Labelled graph counts for caps 3 and 4 via formal Gaussian moments."""

from math import comb, factorial

from flint import fmpz, fmpz_poly

ONE = fmpz_poly([1])
ZERO = fmpz_poly()
X = fmpz_poly([0, 1])


def cubic(limit):
    """Rows of conditional moments for 0 through limit vertices of cap three."""
    mean = X**3 + 2
    variance = 12 - 18 * X**2
    previous, current = ZERO, ONE
    for n in range(limit + 1):
        yield [current.left_shift(j) for j in range(4)]
        previous, current = current, mean * current + n * variance * previous


def quartic(limit):
    """Rows of conditional moments for 0 through limit vertices of cap four."""
    p = -2 * X**4 + 8 * X + 12
    variance = 192 * X**2 - 144
    h0 = p + 3 * X**4 - 6
    h1 = 24 * p + variance - 72
    h2 = 144 * p + 24 * variance
    h3 = 144 * variance
    current, prev, prev2, prev3 = ONE, ZERO, ZERO, ZERO
    last = [ZERO] * 5
    for n in range(limit + 1):
        row = [current]
        for j in range(4):
            row.append(row[j].left_shift(2) - 2 * j * row[j - 1] - 12 * n * last[j + 1])
        yield row
        last = row
        next_poly = (
            (h0 - 24 * n) * current
            + n * (h1 - 144 * (n - 1)) * prev
            + n * (n - 1) * h2 * prev2
            + n * (n - 1) * (n - 2) * h3 * prev3
        )
        current, prev, prev2, prev3 = next_poly, current, prev, prev2


def profiles(orders, d):
    """Counts with n caps d and j additional caps d−2, for 0 ≤ j ≤ d."""
    orders = frozenset(orders)
    if not orders or min(orders) < 0 or d not in (3, 4):
        raise ValueError("Expected nonnegative orders and cap 3 or 4")
    moments = [fmpz(1), fmpz(1)]
    rows = cubic if d == 3 else quartic
    for n, polys in enumerate(rows(max(orders))):
        if n not in orders:
            continue
        while len(moments) <= d * n + (d - 2) * d:
            moments.append(moments[-1] + (len(moments) - 1) * moments[-2])
        scale = fmpz(factorial(d)) ** n
        counts = []
        for j, poly in enumerate(polys):
            value = sum(v * moments[i] for i, v in enumerate(poly.coeffs()))
            count, rem = divmod(value, scale * factorial(d - 2) ** j)
            if rem or count < 1:
                raise ArithmeticError(f"Bad labelled count for {(n, d, j)}")
            counts.append(int(count))
        yield n, counts


def twin_counts(orders, d):
    """Labelled graphs and pairs (graph, automorphism transposition)."""
    orders = frozenset(orders)
    if not orders or min(orders) < d + 2:
        raise ValueError("Supply orders from d+2 onwards")
    need = {n - j for n in orders for j in (0, *range(2, d + 3))}
    table = dict(profiles(need, d))
    for n in sorted(orders):
        fixed = sum(
            (2 if j < d else 1) * comb(n - 2, j) * table[n - 2 - j][j] for j in range(d + 1)
        )
        yield n, table[n][0], comb(n, 2) * fixed
