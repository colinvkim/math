"""Independent checks of the trimmed tree, capacities and common neighborhoods."""

from itertools import combinations, product
from math import comb

import networkx as nx


def check_trees():
    cases = diameters = 0
    for n in range(4, 13):
        for tree in nx.nonisomorphic_trees(n):
            parts = nx.bipartite.sets(tree)
            for x, y in (parts, parts[::-1]):
                a = len(x)
                if not 2 <= a <= len(y):
                    continue
                cases += 1
                middle = {v for v in y if tree.degree[v] >= 2}
                trim = tree.subgraph(x | middle).copy()
                leaves = {v for v, d in trim.degree if d == 1}
                universal = any(tree.degree[v] == a for v in y)
                if not leaves <= x or (len(middle) == 1) != universal:
                    raise AssertionError(("trimming", tree.edges, x))
                if universal:
                    continue
                if not (2 <= len(middle) <= a - 1 and 2 <= len(leaves) <= a - 1):
                    raise AssertionError(("sizes", tree.edges, x))
                paths = [nx.shortest_path(trim, u, v) for u, v in combinations(leaves, 2)]
                longest = max(map(len, paths))
                for path in paths:
                    if len(path) != longest:
                        continue
                    for order in (path, path[::-1]):
                        diameters += 1
                        y1, x0, y2 = order[1], order[2], order[-2]
                        if (
                            y1 == y2
                            or set(trim[y1]) - leaves != {x0}
                            or not set(trim[y2]) & leaves
                            or not nx.is_connected(trim.subgraph(set(trim) - leaves - {y1}))
                        ):
                            raise AssertionError(("terminal choices", order, tree.edges, x))
    return cases, diameters


def assignments(graph, z, capacities):
    """Compare the condition with a matching for each choice of preimages."""
    t = len(capacities)
    max_degree = max(dict(graph.degree).values())
    if len(graph) + z - 1 != t * z + sum(capacities):
        raise ValueError("wrong host size")
    if min(capacities) < z * max_degree:
        raise ValueError("capacity bound absent")
    vertices = set(graph)
    slots = [(j, k) for j, number in enumerate(capacities) for k in range(number)]
    total = accepted = 0

    def fill(remaining, sides, omitted):
        nonlocal total, accepted
        if len(sides) < t:
            for gap in range(z - omitted):
                for group in combinations(sorted(remaining), z - gap):
                    fill(remaining - set(group), sides + [group], omitted + gap)
            return
        total += 1
        predicted = all(
            any(all(x not in graph[y] for y in side) for side in sides) for x in remaining
        )
        link = nx.Graph()
        link.add_nodes_from(remaining)
        link.add_nodes_from(slots)
        for vertex in remaining:
            for slot in slots:
                if set(graph[vertex]).isdisjoint(sides[slot[0]]):
                    link.add_edge(vertex, slot)
        observed = len(nx.bipartite.maximum_matching(link, top_nodes=remaining)) == 2 * len(
            remaining
        )
        if predicted != observed:
            raise AssertionError(("assignment", graph.edges, z, capacities, sides))
        accepted += predicted

    fill(vertices, [], 0)
    return total, accepted


def check_small_side():
    graph = nx.power(nx.cycle_graph(10), 2)
    if not set(graph[0]).isdisjoint(graph[5]):
        raise AssertionError("no witness at distance five")
    red = nx.disjoint_union(nx.star_graph(3), nx.star_graph(5))
    if nx.isomorphism.GraphMatcher(nx.complement(red), graph).subgraph_is_monomorphic():
        raise AssertionError("expected a counterexample with a three-vertex side")


def incidence(t, p):
    """Small prime fields only. Keep self-incidence in the relation."""
    if p not in (2, 3):
        raise ValueError(p)
    points = [v for v in product(range(p), repeat=t + 1) if next((x for x in v if x), None) == 1]
    inc = [
        [j for j, y in enumerate(points) if sum(u * v for u, v in zip(x, y, strict=True)) % p == 0]
        for x in points
    ]
    if len(points) != (p ** (t + 1) - 1) // (p - 1) or any(
        len(row) != (p**t - 1) // (p - 1) for row in inc
    ):
        raise AssertionError(("wrong projective counts", t, p))
    return inc


def product_graph(t, p, s, z):
    left, right = incidence(t, p), incidence(t, s)
    width = len(right)
    m = len(left) * width
    rows = [
        sum(1 << (x * width + y) for x in neigh for y in nbrs) for neigh in left for nbrs in right
    ]
    start = 0
    for u, neighbors in enumerate(left):
        for leaves in product(neighbors, repeat=t - 1):
            fibers = {u, *leaves}
            for _ in range(t * z + 1):
                helper = start % m
                start += 1
                for v in fibers:
                    for w in range(v * width, (v + 1) * width):
                        rows[w] |= 1 << helper
                        rows[helper] |= 1 << w
    for i in range(m):
        rows[i] &= ~(1 << i)
    if any(
        bool(rows[i] & (1 << j)) != bool(rows[j] & (1 << i)) for i, j in combinations(range(m), 2)
    ):
        raise AssertionError("asymmetric construction")
    return rows


def check_products():
    # Test all triples directly, without using the orthogonal-point argument.
    triples = product_graph(3, 2, 2, 1)
    if any(
        not triples[i] & triples[j] & triples[k] for i, j, k in combinations(range(len(triples)), 3)
    ):
        raise AssertionError("triple without common neighbor")
    # Two disjoint nonempty sets of size one or two, all cardinality choices.
    pairs = product_graph(2, 2, 2, 2)
    vertices = range(len(pairs))
    groups = [(1 << i, row) for i, row in enumerate(pairs)]
    groups += [((1 << i) | (1 << j), pairs[i] | pairs[j]) for i, j in combinations(vertices, 2)]
    count = 0
    for (a, x), (b, y) in combinations(groups, 2):
        if a & b:
            continue
        if not x & y & ~(a | b):
            raise AssertionError(("external common neighbor", a, b))
        count += 1
    return comb(len(triples), 3), count


if __name__ == "__main__":
    print("oriented trees and longest paths", check_trees())
    for graph, z, sides in [
        (nx.path_graph(11), 2, (4, 4)),
        (nx.cycle_graph(12), 2, (4, 5)),
        (nx.circular_ladder_graph(6), 1, (3, 3, 3)),
    ]:
        print("placements and successes", len(graph), z, sides, assignments(graph, z, sides))
    check_small_side()
    print("projective triples and pairs of sets", check_products())
