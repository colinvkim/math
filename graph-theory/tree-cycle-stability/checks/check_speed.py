"""Compare the shape recursion with direct tests of all independent sets."""

from collections import Counter

import networkx as nx
from deletion import degree
from speed import Thresholds, thresholds


def require(ok, *what):
    if not ok:
        raise ArithmeticError(what)


def brute(t):
    order = list(t)
    rows = [sum(1 << order.index(u) for u in t[v]) for v in order]
    n = len(rows)
    best = [n] * 4
    tested = 0
    for mask in range(1 << n):
        size = mask.bit_count()
        if any(mask >> i & 1 and row & mask for i, row in enumerate(rows)):
            continue
        tested += 1
        adj = [0 if mask >> i & 1 else row & ~mask for i, row in enumerate(rows)]
        deg = [row.bit_count() for row in adj]
        internal = sum(1 << i for i, d in enumerate(deg) if d > 1)
        if not any(internal >> i & 1 and row & internal for i, row in enumerate(adj)):
            best[0] = min(best[0], size)
        if max(deg) <= 2:
            best[1] = min(best[1], size)
        if max(deg) > 3:
            continue
        hubs = sum(1 << i for i, d in enumerate(deg) if d == 3)
        seen = 0
        for i in range(n):
            if hubs >> i & 1:
                if seen >> i & 1:
                    break
                queue = [i]
                while queue:
                    v = queue.pop()
                    if not (seen >> v & 1):
                        seen |= 1 << v
                        queue.extend(j for j in range(n) if adj[v] >> j & 1)
        else:
            best[3] = min(best[3], size)
            if all(row & ~internal for i, row in enumerate(adj) if hubs >> i & 1):
                best[2] = min(best[2], size)
    return Thresholds(*best), tested


def examples():
    for k, expected in ((0, "partition"), (3, "exponential")):
        t = nx.path_graph(5)
        t.add_edges_from((i, len(t)) for i in [0, 0, 4, 4] + [2] * k)
        costs = thresholds(t)
        require(costs.regime(1) == expected and degree(t, 1) == 2, k, costs)
    t = nx.Graph([(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (0, 6), (6, 7)])
    t.add_edges_from((1, i) for i in range(8, 12))
    costs = thresholds(t)
    require(degree(t, 2) == 3 and costs.fork > 1 and costs.linear == 2, costs)
    require(costs.regime(1) == "exponential", costs)


def separation():
    total = 0
    for leaves, expected in [
        ((6, 0, 0, 3), "polynomial"),
        ((5, 0, 1, 3), "partition"),
        ((3, 2, 1, 3), "exponential"),
        ((4, 2, 0, 3), "factorial"),
    ]:
        base = nx.path_graph(7)
        for pos, count in enumerate(leaves):
            for _ in range(count):
                base.add_edge(2 * pos, len(base))
        require(thresholds(base).regime(2) == expected and degree(base, 1) == 3)
        for h in range(1, 7):
            for v in (1, 2, 5):
                for extra in (0, 9):
                    t = base.copy()
                    for i in range(v):
                        u = len(t)
                        t.add_edge(7, u)
                        for _ in range(5 + (extra if i == 0 else 0)):
                            t.add_edge(u, len(t))
                        if i == 0:
                            for _ in range(h - 1):
                                point = len(t)
                                t.add_edges_from([(u, point), (point, point + 1)])
                    a, b = sorted(map(len, nx.bipartite.sets(t)))
                    require(a == v + h + 3 and b == 5 * a - 4 * h - 4 + extra, a, b)
                    require(
                        thresholds(t).regime(v + 2) == expected and degree(t, h) == 3,
                        leaves,
                        h,
                        v,
                        extra,
                    )
                    total += 1
    return total


def main():
    examples()
    print("All four growth rates with forced extra centers", separation())
    counts = Counter()
    for n in range(2, 12):
        for t in nx.nonisomorphic_trees(n):
            expected, tested = brute(t)
            actual = thresholds(t)
            require(actual == expected, tuple(t.edges), actual, expected)
            counts["trees"] += 1
            counts["independent sets"] += tested
            for budget in range(min(map(len, nx.bipartite.sets(t)))):
                counts[actual.regime(budget)] += 1
    print("Direct shape checks", dict(counts))


if __name__ == "__main__":
    main()
