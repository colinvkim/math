"""Direct Cayley difference counts, then exact product and endpoint tests."""

from fractions import Fraction as Q
from itertools import combinations

import numpy as np


def require(ok, data):
    if not ok:
        raise ValueError(data)


def count(q):
    """Tabulate every ordered difference of nonzero isotropic vectors.

    The four coordinates range from 0 to q-1. Encode in radix 2q-1.
    Translating each signed difference by (q-1,...,q-1) avoids carries.
    Fold the four histograms modulo q at the end.
    """
    require(q in (19, 23), q)
    a, b, c, d = np.indices((q,) * 4, dtype=np.int32)
    edge = (a * b + c * c + d * d) % q == 0
    zero = (0,) * 4
    edge[zero] = False
    step = 2 * q - 1
    points = (((a[edge] * step + b[edge]) * step + c[edge]) * step + d[edge]).astype(np.int32)
    degree = len(points)
    offset = (step**4 - 1) // 2
    distinct = np.zeros(step**4, dtype=np.int64)
    block = 512
    for i in range(0, len(points), block):
        diff = points[i : i + block, None] - points + offset
        distinct += np.bincount(diff.ravel(), minlength=len(distinct))
    table = distinct.reshape((step,) * 4)
    for j in range(4):
        start = np.take(table, np.arange(q - 1, step), axis=j).copy()
        tail = np.take(table, np.arange(q - 1), axis=j)
        sub = [slice(None)] * 4
        sub[j] = slice(1, None)
        start[tuple(sub)] += tail
        table = start
    non = ~edge
    non[zero] = False
    require(table.sum() == degree**2 and table[zero] == degree, "diagonal")
    require(np.all(table[edge] == q - 2), "edge")
    require(np.all(table[non] == q * (q - 1)), "nonedge")
    require(degree == (q - 1) * (q * q + 1), "degree")
    print(
        "field",
        q,
        "ordered differences",
        degree**2,
        "degree",
        degree,
        "nonedge count",
        int(table[non].min()),
        "offsets checked",
        q**4,
    )
    return q**4, degree, int(table[non].min())


def product(v, k, mu):
    """Count the relation types directly on the 21 outer labels."""
    labels = list(map(set, combinations(range(7), 2)))

    def row(s):
        return [0 if t == s else 1 if s & t else 2 for t in labels]

    size = [0, k, v]
    degree = {sum(size[i] for i in row(s)) for s in labels}
    require(degree == {1368370}, "outer degree")
    low = 21 * v
    for s in labels:
        for t in labels:
            if not s & t:
                continue
            # Same label allows adjacent, nonadjacent and equal inner coordinates.
            for both in [k, mu, 17] if s == t else [k, mu]:
                common = [[0, 0, 0], [0, both, k], [0, k, v]]
                total = sum(common[i][j] for i, j in zip(row(s), row(t), strict=True))
                low = min(low, total)
    require(low == 835764, "minimum codegree")
    n = 3 * 21 * v
    red_degree = n - 1 - 3 * degree.pop()
    cap = Q(n - 3 * low, n)
    require(2 * red_degree > n and cap == Q(633659, 912247) < Q(389, 560), "witness")
    print("finite", n, "red degree", red_degree, "union fraction", cap)


def curve(params, x):
    v, k, u = params
    t = (v * x - k) / (v - 1 - k)
    require(0 <= t <= 1, "density")
    y = (u + 2 * (k - u) * t + (v - 2 - 2 * k + u) * t * t) / v
    require(x * x < y < Q(k, v), "benefit")
    return t, y


def limits(a, b):
    x = Q(1, 20)
    t, y = curve(a, x)
    bound = 1 - (6 + 8 * x + 5 * y) / 21
    cut = 1 / (2 * bound - 1)
    require(t == Q(1, 2476080), t)
    require(bound == Q(122682468112673041, 176619819975217920), bound)
    require(0 < bound - Q(5543, 7980) < Q(1, 500000), "comparison")
    require(cut == Q(88309909987608960, 34372558125064081) > Q(280, 109), cut)
    print("limit", bound, "ratio", cut)
    for x, sign in ((Q(47074460, 10**9), -1), (Q(47074461, 10**9), 1)):
        t, y = curve(b, x)
        D = 10 + 16 * x
        M = 5 + 10 * x + 10 * y
        require(sign * (2 * D + M - 27) > 0 and M < 10, "balance")
        require(Q(25108824, 10**7) < 27 / D < Q(25108826, 10**7), "bistar ratio")
        print("bistar", x, "residual sign", sign, "coefficient", 27 / D)


if __name__ == "__main__":
    a, b = count(19), count(23)
    product(*a)
    limits(a, b)
