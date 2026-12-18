"""Recompute the polar slab counts from the quadratic form in §20."""

from fractions import Fraction as Q
from itertools import combinations, product


def require(ok, data):
    if not ok:
        raise ValueError(data)


def test(q):
    squares = {x * x % q for x in range(q)}
    a = next(x for x in range(2, q) if x not in squares)
    field = list(range(q))

    def singular(x, y, u, v):
        return (x * y + u * u - a * v * v) % q == 0

    # Make vectors with first coordinate b a single class. Count paths
    # through the class without using the norm-fiber formula.
    by_slab = [
        [
            (b, y, u, v)
            for y, u, v in product(field, repeat=3)
            if (b or y or u or v) and singular(b, y, u, v)
        ]
        for b in field
    ]
    require([len(c) for c in by_slab] == [q - 1] + [q * q] * (q - 1), "slab degrees")
    cases = 0
    for x, y, u, v in product(field, repeat=4):
        if singular(x, y, u, v):
            continue
        counts = [
            sum(singular(x - b, y - h, u - i, v - j) for b, h, i, j in cls) for cls in by_slab
        ]
        expected = [1 if b in (0, x) else q + 1 for b in field] if x else [0] + [q] * (q - 1)
        require(counts == expected, (q, x, y, u, v, counts))
        cases += 1

    subsets = 0
    for m in range(2, q + 1):
        k, s = (m - 1) * q * q + q - 1, (m - 2) * q + m
        total = m * q**3
        deficit = Q(2 * (q - 1), m * q**4) + Q((q * q - q + 1) ** 2, m * m * q**6)
        require(Q(s, total) - Q(k, total) ** 2 == Q(1, q**3) - deficit, "gain")
        for subset in combinations(field[1:], m - 1):
            used = (0,) + subset
            require(sum(len(by_slab[b]) for b in used) == k, "degree")
            require((m - 1) * q >= s and k >= s, "same slab or twins")
            for x in subset:
                require(sum(1 if b in (0, x) else q + 1 for b in used) == s, "cross")
            subsets += 1
    print("field", q, "nonsquare", a, "displacements", cases, "subsets", subsets)


if __name__ == "__main__":
    for prime in [3, 5, 7, 11]:
        test(prime)
