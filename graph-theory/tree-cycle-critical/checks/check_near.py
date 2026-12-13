"""Tests for the separate written argument at 2n-3, for n=5,6."""

from collections import Counter

import networkx as nx
from check_cases import all_trees, contains_tree, has_cycle, masks, reference, require


def add_vertex(red, mask):
    bit = 1 << len(red)
    return (*[row | (bit if mask >> i & 1 else 0) for i, row in enumerate(red)], mask)


def split(blue, n):
    side = blue[0]
    full = (1 << len(blue)) - 1
    return side.bit_count() in (n - 1, n - 2) and all(
        row == (full ^ side if side >> i & 1 else side) for i, row in enumerate(blue)
    )


def test(red, n, tree, pending, counts):
    # Copies in a prefix persist under arbitrary one-vertex extensions.
    size = len(red)
    counts[f"prefix_{size}"] += 1
    if contains_tree(red, tree):
        return
    full = (1 << size) - 1
    blue = tuple(full ^ row ^ (1 << i) for i, row in enumerate(red))
    missing = [m for m in pending if not has_cycle(blue, m)]
    if not missing:
        return
    if size < 2 * n - 3:
        for mask in range(1 << size):
            test(add_vertex(red, mask), n, tree, missing, counts)
        return
    require(split(blue, n), "unexpected coloring", tree.edges(), red, missing)
    require(all(m % 2 for m in missing), "missing even length", missing)
    require(not reference(red, tree), "matcher disagrees", red)
    counts["split_witnesses"] += 1


def main():
    atlas = [masks(g) for g in nx.graph_atlas_g() if len(g) == 7]
    require(len(atlas) == 1044, "atlas", len(atlas))
    for n in (5, 6):
        for tree in all_trees(n):
            a = min(map(len, nx.bipartite.sets(tree)))
            cutoff = n if a == 1 else 2 * n - a - 1
            counts = Counter()
            for red in atlas:
                test(red, n, tree, range(3, cutoff), counts)
            require(counts["split_witnesses"] > 0, "vacuous", n, tree.edges())
            print(
                n, a, sorted(dict(tree.degree()).values()), dict(sorted(counts.items())), flush=True
            )
            # Just beyond the proved interval, a second construction survives.
            if a == 1:
                graph = nx.disjoint_union(nx.complete_graph(n - 2), nx.complete_graph(n - 2))
                graph.add_edges_from((2 * n - 4, i) for i in range(2 * n - 4))
            else:
                graph = nx.disjoint_union(nx.complete_graph(cutoff - 1), nx.complete_graph(a - 1))
            require(len(graph) == 2 * n - 3 and not split(masks(graph), n), "tie size", n)
            require(not reference(masks(nx.complement(graph)), tree), "tie tree", n)
            require(not has_cycle(masks(graph), cutoff), "tie cycle", n)


if __name__ == "__main__":
    main()
