"""Independently validate pruning, the matching budget and sharp tree examples."""

from collections import Counter

import networkx as nx
from check_parameters import branches
from check_small import require
from classification import independent_threshold, packing_witness, parts


def verify(tree, counts):
    small, large = sorted(nx.bipartite.sets(tree), key=len)
    a, b = len(small), len(large)
    if a == b:
        return
    counts["trees"] += 1
    s = b - a
    q = s // a + 1
    counts["q=1" if q == 1 else "q>=2"] += 1
    deleted = packing_witness(tree)
    residual = tree.subgraph(tree.nodes - deleted)
    require(len(deleted) < a and not tree.subgraph(deleted).size(), tuple(tree.edges), deleted)
    require(all(residual.degree[x] <= q for x in small - deleted))
    require(all(residual.degree[y] <= 1 for y in large - deleted))
    require(independent_threshold(tree) <= q)
    if q == 1 and all(tree.degree[x] >= 2 for x in small):
        supports = {x for y in large if tree.degree[y] == 1 for x in tree[y]}
        if len(supports) <= s:
            counts["pruned"] += 1
            require(residual.size() <= len(supports))
            incidence = sum(tree.degree[u] - 1 for u, degree in residual.degree if degree)
            require(incidence <= 2 * s, tuple(tree.edges), residual.edges, incidence)
        else:
            counts["many supports"] += 1
            incidence = sum(tree.degree[x] - 1 for x in list(supports)[: s + 1])
            require(incidence <= 2 * s)


def main():
    counts = Counter()
    for n in range(3, 15):
        for tree in nx.nonisomorphic_trees(n):
            verify(tree, counts)
    for a in range(1, 10):
        for s in range(1, 4 * a + 2):
            low, more = divmod(a + s - 1, a)
            tree = branches([low + 1] * more + [low] * (a - more))
            require(len(parts(tree)[0]) == a)
            require(independent_threshold(tree) == 1 + s // a, "worst threshold", a, s)
            counts["extremizers"] += 1
    require(counts["pruned"] > 0 and counts["many supports"] > 0)
    print("Pruning and star packing", dict(counts))


if __name__ == "__main__":
    main()
