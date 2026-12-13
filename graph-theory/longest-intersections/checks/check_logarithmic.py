"""Finite stress checks for the binary subspace proof, not an asymptotic test."""

from itertools import permutations, product


def verify(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def binary_rank(rows):
    """Gaussian elimination on integer bitmasks."""
    pivots = {}
    for mask in rows:
        while mask:
            pivot = mask.bit_length()
            if pivot not in pivots:
                pivots[pivot] = mask
                break
            mask ^= pivots[pivot]
    return len(pivots)


def inversions(order):
    ranks = [order.index(i) for i in range(len(order))]
    return [
        sum(1 << j for j, y in enumerate(ranks) if (i - j) * (x - y) < 0)
        for i, x in enumerate(ranks)
    ]


class Partition:
    def __init__(self, n):
        self.parents = list(range(n))
        self.count = n

    def root(self, v):
        while self.parents[v] != v:
            v = self.parents[v]
        return v

    def merge(self, a, b):
        a, b = self.root(a), self.root(b)
        if a != b:
            self.parents[a] = b
            self.count -= 1


def matching_components(x_order, y_order):
    """Independently join inner pairs of X and outer pairs of Y."""
    groups = Partition(max(x_order) + 1)
    absent = groups.count - len(x_order)
    for i in range(0, len(x_order), 2):
        groups.merge(x_order[i], x_order[i + 1])
        groups.merge(y_order[i - 1], y_order[i])
    return groups.count - absent


def direct_count(x_order, y_order):
    return matching_components(x_order, y_order) + matching_components(y_order, x_order)


def check_matchings():
    cases = 0
    for n, expected in [(2, 2), (4, 12), (6, 216), (8, 8608)]:
        x_order = tuple(range(n))
        good = 0
        for order in permutations(x_order):
            a = inversions(order)
            m = [row ^ (((row.bit_count() + 1) % 2) << i) for i, row in enumerate(a)]
            components = direct_count(x_order, order)
            verify(components == 2 + n - binary_rank(m), (order, m, components))
            good += components == 2
            cases += 1
        verify(good == expected, (n, good))
    print(f"Matching circuits and inversion criterion agree on {cases} orders")


def q_rows(b, x):
    for i, row in enumerate(b):
        bx = (row & x).bit_count() % 2
        yield (1 << i) ^ row ^ (bx << i) ^ (row if x >> i & 1 else 0) ^ (row & x)


def boolean_degree(values, n):
    coeffs = values.copy()
    for j in range(n):
        for mask in range(1 << n):
            if mask >> j & 1:
                coeffs[mask] ^= coeffs[mask ^ (1 << j)]
    return max((i.bit_count() for i, value in enumerate(coeffs) if value), default=-1)


def independent_components(order, partial):
    """Color both lists' edges directly, pairing starts and ends separately."""
    n = len(order)
    groups = Partition(2 * (n + 1))
    groups.merge(0, n + 1)
    groups.merge(n, 2 * n + 1)
    for i, switch in enumerate(partial):
        j = order.index(i) + n + 1
        if switch == -1:
            for h in [i + 1, j, j + 1]:
                groups.merge(i, h)
        else:
            groups.merge(i, j + switch)
            groups.merge(i + 1, j + 1 - switch)
    return groups.count


def check_degrees():
    diagonal_count = independent_count = partial_count = 0
    for n in range(1, 6):
        for order in permutations(range(n)):
            a = inversions(order)
            full = set()
            allowed = set()
            for x in range(1 << n):
                if x == 0 or x.bit_count() % 2:
                    allowed.add(x)
                    continue
                left = [i for i in range(n) if x >> i & 1]
                right = [i for i in order if x >> i & 1]
                if direct_count(left, right) == 2:
                    allowed.add(x)
            for d in range(1 << n):
                b = [row ^ (d & (1 << i)) for i, row in enumerate(a)]
                truth = [int(binary_rank(q_rows(b, x)) == n) for x in range(1 << n)]
                if truth[0]:
                    full.add(d)
                verify(all(not value or x in allowed for x, value in enumerate(truth)), (order, d))
                degree = boolean_degree(truth, n)
                verify(2 * degree <= n + binary_rank(b), (order, d, degree))
                diagonal_count += 1

            for partial in product([-1, 0, 1], repeat=n):
                forced = [i for i in range(n) if partial[i] != -1]
                # partial specifies the diagonal of I+B here, hence the opposite switches.
                cols = [a[i] ^ (partial[i] << i) for i in forced]
                deficiency = len(forced) - binary_rank(cols)
                direct = independent_components(order, partial)
                verify(direct == 1 + deficiency, (order, partial, direct))
                partial_count += 1
                if deficiency:
                    continue
                independent_count += 1
                verify(
                    any(all((1 ^ ((d >> i) & 1)) == partial[i] for i in forced) for d in full),
                    ("no completion", order, partial),
                )
    print(f"Boolean degree and support checks passed on {diagonal_count} diagonals")
    print(f"Direct switch-coloring dimensions matched {partial_count} partial diagonals")
    print(f"All {independent_count} independent partial diagonals admitted a completion")


def check_disconnected_witness():
    # X = 1,2,f,3,4 and Y = 2,3,f,4,1 with indices of X numbered from zero.
    order = (1, 3, 2, 4, 0)
    a = inversions(order)
    verify(a[1] == a[4] == 1, a)
    verify(independent_components(order, (0, 0, -1, 0, 0)) == 2, "component witness")
    print("The disconnected complementary routing gives the predicted column dependency")


if __name__ == "__main__":
    check_matchings()
    check_degrees()
    check_disconnected_witness()
