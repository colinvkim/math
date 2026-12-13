"""Independent small checks of the deletion, star, and exterior criteria."""

from collections import Counter
from itertools import combinations

import networkx as nx
from check_patterns import complete
from check_small import contains_tree, require, rows
from classification import (
    exterior_allows,
    exterior_threshold,
    independent_threshold,
    max_internal_degree,
    parts,
    star_witness,
)


def brute(tree, a, d):
    """Enumerate all eligible independent deletions, with no tree recursion."""
    order = tuple(tree)
    neighbors = [sum(1 << order.index(y) for y in tree[x]) for x in order]
    best = d
    for size in range(a):
        for indices in combinations(range(len(tree)), size):
            removed = sum(1 << i for i in indices)
            if any(neighbors[i] & removed for i in indices):
                continue
            best = min(
                best,
                max(
                    (row & ~removed).bit_count()
                    for i, row in enumerate(neighbors)
                    if i not in indices
                ),
            )
    return best


def branches(leaves):
    """Add private leaves at the neighbors of a common vertex."""
    tree = nx.star_graph(len(leaves))
    for i, count in enumerate(leaves, 1):
        for _ in range(count):
            tree.add_edge(i, len(tree))
    return tree


def partitions(total, length, lower=0):
    if length == 1:
        if lower <= total:
            yield (total,)
        return
    for size in range(lower, total // length + 1):
        for tail in partitions(total - size, length - 1, size):
            yield (size, *tail)


def test_stars(tree, z, b):
    """Allow every distribution including unused exterior vertices.

    Exterior blue components are singletons. The tree matcher checks arbitrary
    embeddings and does not assume that only one member of X stays inside.
    """
    c = 2 * b + z
    count = 0
    optimum = 0
    for q in range(1, b):
        star = nx.disjoint_union(nx.star_graph(q), nx.empty_graph(c - q - 1))
        exterior = nx.empty_graph(range(-z, 0))
        witness = star_witness(tree, q)
        ok = False
        for total in range(z + 1):
            for loads in partitions(total, q):
                labels = [i for i, load in enumerate(loads, 1) for _ in range(load)]
                contacts = dict(zip(exterior, labels, strict=False))
                direct = not contains_tree(rows(complete(star, exterior, contacts)), tree)
                if witness and loads == tuple(sorted(witness)):
                    require(direct, "star witness", tuple(tree.edges), q, loads)
                ok |= direct
                count += 1
        require(ok == bool(witness), "star criterion", tuple(tree.edges), q)
        if ok:
            optimum = q
    require(optimum == max_internal_degree(tree), "maximum degree", tuple(tree.edges))
    return count


def test_trees():
    atlas = nx.graph_atlas_g()
    sizes = Counter()
    thresholds = Counter()
    for n in range(3, 13):
        for tree in nx.nonisomorphic_trees(n):
            small, large = sorted(nx.bipartite.sets(tree), key=len)
            a, b = len(small), len(large)
            if a >= b:
                continue
            d = min(tree.degree[x] for x in small)
            k = independent_threshold(tree)
            require(k == brute(tree, a, d), "deletion", tuple(tree.edges))
            require(1 <= k and d - 1 <= k <= d, "threshold interval", k, d)
            thresholds[k] += 1
            sizes["unbalanced"] += 1
            if n <= 10:
                for exterior in atlas:
                    if len(exterior) != a - 1:
                        continue
                    fixed = exterior_threshold(tree, exterior)
                    require(d - 1 <= fixed <= k, "fixed exterior range", fixed, k)
                    require(
                        bool(fixed) == exterior_allows(tree, exterior),
                        "branch cut test",
                        tuple(tree.edges),
                        tuple(exterior.edges),
                    )
                    if nx.density(exterior) == 1 or len(exterior) < 2:
                        require(fixed == k, "blue clique exterior", k, fixed)
                    sizes["exteriors"] += 1
                if d >= 2:
                    sizes["star configurations"] += test_stars(tree, a - 1, b)
    require(sizes["unbalanced"] == 767, "tree count", sizes)
    print("Parameter checks", dict(sizes), "thresholds", dict(sorted(thresholds.items())))


def examples():
    family = [branches((i, 7 - i)) for i in range(4)]
    for t in family:
        small, large = parts(t)
        require((len(small), len(large)) == (2, 8), "common order")
    values = [independent_threshold(t) for t in family]
    require(values == [1, 2, 3, 4], "four speeds", values)
    blue_edge = nx.complete_graph(2)
    red_edge = nx.empty_graph(2)
    for low in range(1, 6):
        t = branches((low, low, low + 2))
        pair = tuple(exterior_threshold(t, g) for g in (blue_edge, red_edge))
        require(pair == (low + 1, low), "exterior switch", low, pair)
    old = branches((1, 1, 2))
    require(independent_threshold(old) == 1, "failed prediction should remain refuted")
    print("Four growth rates", values, "and five exterior switches verified")


if __name__ == "__main__":
    examples()
    test_trees()
