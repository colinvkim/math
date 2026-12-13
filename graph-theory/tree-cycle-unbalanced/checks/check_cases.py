"""Compare the imbalance-two list with red subgraph search and test degree optima."""

from collections import Counter, defaultdict
from itertools import chain

import networkx as nx
from check_parameters import branches
from check_patterns import complete, profiles
from check_small import contains_tree, require, rows
from classification import leaf_witness, max_internal_degree, two_allowed


def direct(tree, active, exterior, contacts):
    red = active.copy()
    red.add_nodes_from(("new", i) for i in range(2 * len(tree)))
    graph = complete(red, exterior, contacts)
    actual = not contains_tree(rows(graph), tree)
    expected = two_allowed(tree, red, exterior, contacts)
    require(
        actual == expected,
        tuple(tree.edges),
        tuple(active.edges),
        tuple(exterior.edges),
        contacts,
        actual,
        expected,
    )


def imbalance_two():
    atlas = [g for g in nx.graph_atlas_g() if len(g) == 4]
    atlas.extend(
        [
            nx.star_graph(4),
            nx.path_graph(5),
            nx.cycle_graph(5),
            nx.disjoint_union_all([nx.path_graph(2)] * 3),
        ]
    )
    total = 0
    # Exhaust the indicated profiles for a <= 3 and take every 23rd at a = 4.
    for a in range(1, 5):
        examples = [
            tree
            for tree in nx.nonisomorphic_trees(2 * a + 2)
            if min(map(len, nx.bipartite.sets(tree))) == a
        ]
        for i, (ext, contacts) in enumerate(profiles(a - 1, range(4))):
            if a == 4 and i % 23:
                continue
            for red in atlas:
                for tree in examples:
                    direct(tree, red, ext, contacts)
                    total += 1
    print("Direct imbalance-two comparisons", total)
    # Nonroot center, with the borderline loads needed for the exceptional rules.
    for a in (5, 7):
        tree = branches([1] * (a - 1))
        for u, v in ((a, 2 * a - 1), (2 * a - 1, 2 * a), (2 * a - 1, 2 * a + 1)):
            tree.add_edge(u, v)
        ext = nx.empty_graph(range(1 - a, 0))
        for h, labels in [
            (nx.star_graph(2), [1, 1, 2, 2]),
            (nx.star_graph(2), [1, 1, 2]),
            (nx.complete_graph(3), [0, 0, 1, 1, 2, 2]),
            (nx.star_graph(3), [1, 1, 2, 2, 3, 3]),
        ]:
            direct(tree, h, ext, dict(zip(ext, labels, strict=False)))
    print("Branching root, triangle and three-edge star tests passed")


def optimum(a, s, q):
    z = a - 1
    low = max(1, a - s)
    if q == 1:
        return 2 * low <= z
    return (q + 1) * low + q <= z or (s >= q * z and q + 1 <= z)


def degree_extrema():
    tree_count = Counter()
    observed = defaultdict(int)
    for n in range(3, 14):
        for tree in nx.nonisomorphic_trees(n):
            small, large = sorted(nx.bipartite.sets(tree), key=len)
            a, b = len(small), len(large)
            if a == b:
                continue
            key = (a, b)
            degree = max_internal_degree(tree)
            observed[key] = max(observed[key], degree)
            tree_count["trees"] += 1
            if min(tree.degree[x] for x in small) == 1:
                require(not degree or optimum(a, b - a, degree), key, degree)
                tree_count["with a leaf"] += 1
    for (a, b), value in observed.items():
        require(value == max(a - 1, (b - 1) // a), a, b, value)
    for a in range(2, 11):
        for s in chain(range(1, 2 * a + 1), [a * a]):
            r, t = divmod(s, a - 1)
            tree = branches([0] + [r + 1] * (a - 1 - t) + [r + 2] * t)
            for q in range(1, a):
                require((leaf_witness(tree, q) is not None) == optimum(a, s, q), a, s, q)
                tree_count["balanced excess tests"] += 1
    print("Degree bounds", dict(tree_count), "part pairs", len(observed))


if __name__ == "__main__":
    degree_extrema()
    imbalance_two()
