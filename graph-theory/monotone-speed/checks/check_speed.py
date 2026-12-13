"""Compare compressed exact LP values with direct tree maps and known families."""

from fractions import Fraction
from itertools import product
from math import inf

import networkx as nx
from speed import choose_root, coefficient, fragments, vertex_states


def require(ok, *witness):
    if not ok:
        raise ArithmeticError(witness)


def double_star(k, ell):
    return nx.Graph(
        [(0, 1)] + [(0, 2 + i) for i in range(k)] + [(1, k + 2 + i) for i in range(ell)]
    )


def locally_maps(graph, tree, u, v):
    """Independent recursion. The test tree is nested tuples. No memoized messages."""

    def branch(remaining, used):
        if not remaining:
            return True
        for w in graph[u]:
            if w == v or w in used:
                continue
            if locally_maps(graph, remaining[0], w, u) and branch(remaining[1:], used | {w}):
                return True
        return False

    return branch(tree, set())


def check_messages(graph, root, states):
    pieces = fragments([root])
    keys = sorted(pieces)
    cap = max(len(root), 1 + max(map(len, keys)))
    msgs = {}
    for u in graph:
        for v in graph[u]:
            msgs[u, v] = sum(
                1 << i for i, subtree in enumerate(keys) if locally_maps(graph, subtree, u, v)
            )
    for u in graph:
        incidences = {}
        for v in graph[u]:
            code = (msgs[v, u], msgs[u, v])
            incidences[code] = min(cap, incidences.get(code, 0) + 1)
        require(incidences in states, "incidence", root, list(graph.edges), u, incidences)


def compare_trees(atlas):
    totals = [0, 0, 0, 0]
    for n in range(2, 8):
        for tree in nx.nonisomorphic_trees(n):
            result = coefficient([tree])
            root = choose_root(tree)
            states = [counts for counts, _ in vertex_states((root,))]
            degrees = dict(tree.degree)
            is_star = max(degrees.values()) == n - 1
            is_path = max(degrees.values()) <= 2
            is_tripod = max(degrees.values()) <= 3 and sum(d == 3 for d in degrees.values()) <= 1
            require((result.value < 1) == (is_star and is_path), list(tree.edges), result)
            require((result.value <= 1) == is_tripod, list(tree.edges), result)
            totals[0] += 1
            for graph in atlas:
                totals[1] += 1
                if any(locally_maps(graph, root, u, None) for u in graph):
                    continue
                totals[2] += 1
                ratio = Fraction(graph.number_of_edges(), len(graph))
                require(ratio <= result.value, ratio, result, root, list(graph.edges))
                require(ratio != result.value or result.attained, "attainment", result)
                check_messages(graph, root, states)
                totals[3] += len(graph)
    print("Trees, pairs, no local map, incidence rows", *totals)


def expect(family, value, achieved):
    sol = coefficient(family)
    require(sol.value == value and sol.attained == achieved, value, achieved, sol)


def families():
    count = 0
    for k in range(1, 9):
        expect([nx.star_graph(k)], Fraction(k - 1, 2), True)
        if k <= 6:
            expect([nx.path_graph(k + 3)], 1, False)
            count += 1
        expect([nx.path_graph(4), nx.star_graph(k + 1)], Fraction(k, k + 1), True)
        count += 2
    for k in range(1, 6):
        for ell in range(k, 12):
            expect([double_star(k, ell)], max(k, Fraction(ell, 2)), ell >= 2 * k)
            count += 1
        for d in range(k + 1, 10):
            # Δ ≤ d and no adjacent degrees greater than k. K_{k,d}
            # attains the bound from min(k * #small, (k #small + d #big) / 2).
            expect([double_star(k, k), nx.star_graph(d + 1)], Fraction(k * d, k + d), True)
            count += 1
    for a, b in product(range(1, 6), repeat=2):
        forest = nx.disjoint_union(nx.star_graph(a), nx.star_graph(b))
        forest.add_node(len(forest))
        expect([forest, nx.cycle_graph(3)], Fraction(max(a, b) - 1, 2), True)
        count += 1
    expect([nx.complete_graph(4)], inf, False)
    expect([], inf, False)
    try:
        coefficient([nx.empty_graph(2)])
    except ValueError:
        pass
    else:
        raise ArithmeticError("edgeless exclusion accepted")
    print("Analytic families and boundary cases", count + 3)


if __name__ == "__main__":
    families()
    compare_trees([g for g in nx.graph_atlas_g() if 1 <= len(g) <= 7])
