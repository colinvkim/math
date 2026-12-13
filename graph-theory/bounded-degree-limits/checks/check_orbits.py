"""Compare cycle types, independent graph atlas, partition products and cap moments."""

from collections import Counter
from fractions import Fraction
from math import factorial

import networkx as nx
from check_ports import P2
from moments import profiles, twin_counts
from orbits import fixed, kappa, labelled, sum_by_support, transpositions


def require(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def from_atlas():
    hist = Counter()
    tests = 0
    for g in nx.graph_atlas_g():
        n = len(g)
        deg = max(dict(g.degree).values(), default=0)
        if deg > 4:
            continue
        counts = Counter()
        for perm in nx.isomorphism.GraphMatcher(g, g).isomorphisms_iter():
            counts[sum(u != v for u, v in perm.items())] += 1
        weight, rem = divmod(factorial(n), counts.total())
        require(rem == 0, n, counts)
        for d in range(deg, 5):
            for size, num in counts.items():
                hist[n, d, size] += num * weight
        tests += 1
    for n in range(8):
        for d in range(5):
            direct = [hist[n, d, i] for i in range(n + 1)]
            require(direct == sum_by_support(n, d), "atlas", n, d, direct)
    print("Support distribution agrees with the atlas on", tests, "classes")


def exact(n, d):
    counts = sum_by_support(n, d)
    orbits, remainder = divmod(sum(counts), factorial(n))
    require(remainder == 0 and counts[1] == 0, n, d, counts)
    require(counts[2] == transpositions(n, d), "twins", n, d)
    if d == 2:
        require(orbits == P2[n], "partitions", n)
    else:
        scaled = n ** (d - 2) * (sum(counts) - counts[0]) / counts[0]
        print("Orbits", n, d, orbits, "scaled excess", round(scaled, 9))
    return orbits


def main():
    from_atlas()
    require(kappa(3) == Fraction(68, 9) and kappa(4) == Fraction(2115, 64), "leading constant")
    for d in (2, 3, 4):
        for n in range(8, 21):
            result = exact(n, d)
        require(result == {2: 3592, 3: 2072841143, 4: 5162063874581999}[d], "order 20", d)
        fixed.cache_clear()
    for d in (3, 4):
        for n, row in profiles(range(25), d):
            for j, count in enumerate(row):
                require(labelled([d] * n + [d - 2] * j) == count, "moments", d, n, j)
        for n, num, pairs in twin_counts([24, 48, 96, 192, 384, 768], d):
            if n <= 24:
                require(
                    num == labelled([d] * n) and pairs == transpositions(n, d),
                    "transposition",
                    d,
                    n,
                )
            print("Scaled transposition term", n, d, round(n ** (d - 2) * pairs / num, 9))
        fixed.cache_clear()


if __name__ == "__main__":
    main()
