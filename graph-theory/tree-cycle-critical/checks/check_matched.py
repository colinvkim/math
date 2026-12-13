"""Critical colorings and one-vertex extensions for small balanced trees."""

from collections import Counter, defaultdict
from itertools import combinations

import networkx as nx
from check_cases import contains_tree, has_cycle, masks, reference, require
from check_near import add_vertex


def graph(rows):
    g = nx.empty_graph(len(rows))
    g.add_edges_from((i, j) for i, j in combinations(g, 2) if rows[i] >> j & 1)
    return g


def complement(rows):
    full = (1 << len(rows)) - 1
    return tuple(full ^ (1 << i) ^ x for i, x in enumerate(rows))


def survivors(tree, m, atlas):
    """Prune only by a witnessed target or by tested graph isomorphism."""
    order = m + len(tree) // 2 - 2
    pool = atlas
    start = len(atlas[0])
    for k in range(start, order + 1):
        groups = defaultdict(list)
        for base in pool:
            for mask in range(1 if k == start else 1 << (k - 1)):
                red = base if k == start else add_vertex(base, mask)
                if contains_tree(red, tree) or (k >= m and has_cycle(complement(red), m)):
                    continue
                key = tuple(sorted(row.bit_count() for row in red))
                g = graph(red)
                if not any(nx.is_isomorphic(g, h) for h in groups[key]):
                    groups[key].append(g)
        pool = [masks(g) for group in groups.values() for g in group]
    return pool


def classify(blue, m, a, matched):
    g = graph(blue)
    if (
        m == 3 * a
        and m % 2
        and nx.is_isomorphic(g, nx.complete_bipartite_graph(2 * a - 1, 2 * a - 1))
    ):
        return "bipartite"
    core = max(nx.find_cliques(g), key=len)
    require(len(core) == m - 1, "missing clique", m, blue)
    outer = g.subgraph(set(g) - set(core))
    if not matched:
        require(outer.number_of_edges() == (a - 1) * (a - 2) // 2, "exterior", blue)
    for component in nx.connected_components(outer):
        contacts = {y for x in component for y in g[x] if y in core}
        require(len(contacts) <= 1, "multiple contacts", component, contacts)
    return "clique"


def closing_pairs(blue, m):
    """Each bit pair can close an old path through the new vertex."""
    n = len(blue)
    pairs = []
    for x, y in combinations(range(n), 2):
        mask = (1 << x) | (1 << y)
        # The old graph is C_m-free, so every new cycle uses both edges.
        if has_cycle(add_vertex(blue, mask), m):
            pairs.append(mask)
    return pairs


def extensions(red, k, tree, pairs):
    # An extension is specified by its contact set and the subset colored red.
    total = 0
    for contacts in combinations(range(len(red)), k):
        chosen = sum(1 << x for x in contacts)
        subset = chosen
        while True:
            blue = chosen ^ subset
            require(
                any(pair & blue == pair for pair in pairs)
                or contains_tree(add_vertex(red, subset), tree),
                "surviving extension",
                red,
                contacts,
                subset,
            )
            total += 1
            if subset == 0:
                break
            subset = (subset - 1) & chosen
    return total


def main():
    for a, m in ((2, 6), (2, 7), (3, 9), (3, 10)):
        start = min(7, m + a - 2)
        atlas = [masks(g) for g in nx.graph_atlas_g() if len(g) == start]
        require(len(atlas) == {6: 156, 7: 1044}[start], "atlas", start)
        trees = [
            t for t in nx.nonisomorphic_trees(2 * a) if min(map(len, nx.bipartite.sets(t))) == a
        ]
        require(len(trees) == {2: 1, 3: 3}[a], "balanced trees", a)
        for t in trees:
            matched = len(nx.max_weight_matching(t, maxcardinality=True)) == a
            types = Counter()
            total = 0
            for red in survivors(t, m, atlas):
                require(not reference(red, t), "unexpected red copy", red)
                blue = complement(red)
                kind = classify(blue, m, a, matched)
                types[kind] += 1
                k = 2 * a if kind == "bipartite" else a + 1
                total += extensions(red, k, t, closing_pairs(blue, m))
            expected = {"clique": 7 if a == 3 and matched else a}
            if m == 3 * a and m % 2:
                expected["bipartite"] = 1
            require(types == expected, "isomorphism classes", types, t.edges())
            print(
                2 * a,
                m,
                matched,
                sorted(dict(t.degree()).values()),
                dict(types),
                total,
                "extensions",
            )


if __name__ == "__main__":
    main()
