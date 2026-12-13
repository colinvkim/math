"""Disjoint-star tests by unrestricted red tree embedding and extremal core checks."""

from collections import Counter
from itertools import combinations_with_replacement

import networkx as nx
from check_parameters import branches
from check_patterns import complete
from check_small import contains_tree, require, rows
from classification import exterior_threshold, free_degree, independent_threshold
from packing import bound, leading, realized, test


def saturations(z, k, h):
    # Complete each blue exterior component to a clique and copy its contact
    # to the whole clique. Merge cliques with a common target. Isolates in
    # the interior cannot be needed as marked targets in an upper-bound test.
    # To cover them explicitly give them z additional positions.
    count = h * (k + 1)
    seen = set()
    for labels in combinations_with_replacement(range(count + z), z):
        pieces = []
        for i in range(h):
            c = i * (k + 1)
            pieces.append((labels.count(c), *sorted(labels.count(c + j) for j in range(1, k + 1))))
        key = (
            tuple(sorted(pieces)),
            tuple(sorted(labels.count(j) for j in range(count, count + z))),
        )
        if key in seen:
            continue
        seen.add(key)
        exterior = nx.empty_graph(range(-z, 0))
        contacts = dict(zip(exterior, labels, strict=True))
        for u in exterior:
            for v in exterior:
                if u < v and contacts[u] == contacts[v]:
                    exterior.add_edge(u, v)
        yield exterior, contacts


def upper():
    counts = Counter()
    for n in range(3, 11):
        for tree in nx.nonisomorphic_trees(n):
            a, b = sorted(map(len, nx.bipartite.sets(tree)))
            if a == b:
                continue
            counts["trees"] += 1
            m = a + 2 * b
            for k in range(1, b):
                h = bound(a, b, m, k) + 1
                if h * (k + 1) > m - 1:
                    continue
                red = nx.disjoint_union_all([nx.star_graph(k) for _ in range(h)])
                red.add_nodes_from(range(m - 1))
                for blue, contacts in saturations(a - 1, k, h):
                    full = complete(red, blue, contacts)
                    require(
                        contains_tree(rows(full), tree), "upper", tuple(tree.edges), k, contacts
                    )
                    counts["prohibited"] += 1
    return dict(counts)


def lower():
    counts = Counter()
    for a in range(1, 5):
        for b in range(a + 1, 11):
            for k in range(1, b + 1):
                m = a + 2 * b
                h = bound(a, b, m, k)
                tree, red, blue, contacts = realized(a, b, m, k)
                require(len(red) == m - 1 and len(blue) == a - 1 and len(tree) == a + b)
                stars = [red.subgraph(c) for c in nx.connected_components(red) if len(c) > 1]
                require(
                    len(stars) == h and all(nx.is_isomorphic(g, nx.star_graph(k)) for g in stars)
                )
                for comp in nx.connected_components(blue):
                    require(len({contacts[v] for v in comp if v in contacts}) <= 1)
                full = complete(red, blue, contacts)
                require(not contains_tree(rows(full), tree), "extremizer", a, b, k, h)
                counts["extremizers"] += 1
    for k in range(2, 19):
        for a in range(2, 181):
            b = a * k
            for h in range(1, 2 + (a - 1) // k):
                exact = a - 1 >= k * h * (1 + k * (h - 1) // (k - 1))
                require(test(a, b, k, h) == exact, "boundary", k, a, h)
                counts["boundary"] += 1
    require(bound(12, 24, 60, 2) == 1 and bound(13, 26, 65, 2) == 2)
    return dict(counts)


def ball(*branching):
    g, layer = nx.empty_graph(1), [0]
    for b in branching:
        new = []
        for x in layer:
            for _ in range(b):
                new.append(len(g))
                g.add_edge(x, len(g))
        layer = new
    return g


def powers():
    count = 0
    for a in (2, 3):
        z = a - 1
        for t in (3, 4):
            d = t - 1
            for change in (0, 1):
                tree = branches([t - change, t + change] + [t] * (a - 2))
                require(independent_threshold(tree) == t, "free degree")
                regular = ball(d, d - 1)
                high = ball(t, d, d - 1)
                blue = nx.empty_graph(range(-z, 0))
                marks = {u: i * len(regular) for i, u in enumerate(blue)}
                if change:
                    red = nx.disjoint_union_all([regular] * z)
                    twice = 2 * z
                else:
                    old = nx.disjoint_union_all([ball(t, d - 1)] + [high] * z)
                    shared = nx.complete_graph(range(-z, 0))
                    contact = {u: 0 for u in shared}
                    # Additional private leaves can use Z when z > 1.
                    require(
                        (free_degree(tree, old, shared, contact) is None) == (z > 1),
                        "shared mark",
                        a,
                        t,
                    )
                    if z == 1:
                        red = old
                        twice = t + 6
                        require(free_degree(tree, old, blue, {}) is None, "missed contact")
                    else:
                        red = nx.disjoint_union_all([regular] * z + [high])
                        twice = 2 * z + t + 3
                        bad = nx.disjoint_union(red, high)
                        require(free_degree(tree, bad, blue, marks) is None, "two full stars")
                detail = free_degree(tree, red, blue, marks)
                require(detail is not None, "leading type", a, t, change)
                level, core, boundary = detail
                capacity = sum(level - core.degree[i] for i in boundary)
                require(level == d and len(red) == len(core) and boundary)
                require(capacity - (d - 2) * len(core) == twice, "power", a, t, change)
                leaves = [t - change, t + change] + [t] * (a - 2)
                require(leading(leaves)[:2] == (d, twice), "equal and perturbed", leaves)
                count += 1
    return count


def general_arms():
    counts = Counter()
    for z in (1, 2, 3):
        for leaves in combinations_with_replacement(range(2, 6), z + 1):
            if min(leaves) == 2 and sum(leaves) < 2 * len(leaves) + z:
                continue
            tree = branches(leaves)
            degree, twice, types = leading(leaves)
            require(independent_threshold(tree) == degree + 1, "independent", leaves)
            possible = 0
            for blue in nx.graph_atlas_g():
                if len(blue) != z:
                    continue
                reached = exterior_threshold(tree, blue) - 1
                if reached == degree:
                    possible = max(possible, nx.number_connected_components(blue))
                counts["exteriors"] += 1
            if degree == min(leaves):
                require((twice, types) == (2 * possible, [("regular", possible)]), "marks", leaves)
            counts["trees"] += 1
    require(leading((4, 4, 4, 4, 4, 5)) == (3, 17, [("shared", 2), ("distinct", 1)]))
    tree = branches((3, 3, 4))
    blue = nx.complete_graph([-1, -2])
    marks = {-1: 0, -2: 0}
    full = ball(3, 2, 1)
    example = nx.disjoint_union_all([ball(3, 1), full, full])
    d, core, boundary = free_degree(tree, example, blue, marks)
    require(d == 2 and len(core) == len(example) and len(boundary) == 15)
    require(leading((3, 3, 4)) == (2, 15, [("shared", 2)]))
    require(free_degree(tree, nx.disjoint_union(example, full), blue, marks) is None)
    return dict(counts)


if __name__ == "__main__":
    print("Direct saturation", upper())
    print("Sharp examples", lower())
    print("Equal and perturbed leading cores", powers())
    print("General arm profiles", general_arms())
