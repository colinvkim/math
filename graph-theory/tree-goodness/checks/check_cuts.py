"""Test the local blue obstructions and the red double stars.

The finite hosts are much smaller than the sufficient order bound for the
global classification. This tests only the exact stated template reductions.
"""

from itertools import combinations

import networkx as nx


def contains(host, guest):
    return nx.isomorphism.GraphMatcher(host, guest).subgraph_is_monomorphic()


def template(m, a, b, k, restrict=False):
    """Blue and red hosts of order m-1+a. Use the last exterior point as apex."""
    c = k - 1
    if m - 1 < a * c:
        raise ValueError("Insufficient space for the disjoint contacts")
    apex, n = a - 1, m - 1 + a
    blue, red = nx.Graph(), nx.Graph()
    for graph in (blue, red):
        graph.add_nodes_from(range(n))
    blue.add_edges_from(combinations(range(a), 2))
    blue.add_edges_from(combinations(range(a, n), 2))
    for i in range(a):
        for j in range(a, n):
            row = (j - a) // c
            if row == i:
                blue.add_edge(i, j)
            elif i != apex or row < apex:
                red.add_edge(i, j)
    if restrict and k <= b + 1:
        for edge in combinations(range(a, a + c), 2):
            blue.remove_edge(*edge)
            red.add_edge(*edge)
    if red.degree[apex] + blue.degree[apex] != a * k - 1:
        raise ValueError("Incorrect apex degree")
    return blue, red


def small_cut(g, a, k):
    for count in range(1, a + 1):
        for block in combinations(g, count):
            inside = set(block)
            if all(len(set(g[x]) - inside) <= k - 1 for x in inside) and all(
                len(set(g[y]) & inside) <= 1 for y in set(g) - inside
            ):
                return True
    return False


def edge_test(g, b, k):
    def independent(u):
        return g.subgraph(g[u]).number_of_edges() == 0

    return any(
        g.degree[u] == g.degree[v] == k
        and not (g[u].keys() & g[v].keys())
        and (k > b + 1 or independent(u) or independent(v))
        for u, v in g.edges
    )


def centers(red, a, b):
    # A degree-a center needs a-1 leaves disjoint from the other center's b-1.
    for x in red:
        for y in red[x]:
            if (
                red.degree[x] >= a
                and red.degree[y] >= b
                and len(set(red[x]) | set(red[y])) >= a + b
            ):
                return True
    return False


def check_host(g, a, b, k, restrict=False):
    blue, red = template(len(g), a, b, k, restrict)
    expected = edge_test(g, b, k) if restrict else small_cut(g, a, k)
    if contains(blue, g) != expected or centers(red, a, b):
        raise ValueError(("template", a, b, k, list(g.edges), expected))
    return int(expected)


def samples():
    for g in nx.graph_atlas_g():
        if 4 <= len(g) and nx.is_connected(g) and min(dict(g.degree).values()) >= 2:
            yield g
    # Complete bipartite examples have no shared neighbor on an edge.
    # The extra cases test the range where W cannot be made red-complete.
    for k in (4, 5):
        yield nx.complete_bipartite_graph(k, k)


def main():
    total, positive = [0, 0], [0, 0]
    for g in samples():
        k = min(dict(g.degree).values())
        if 2 * (k - 1) > len(g) - 1:
            continue
        for b in (2, 3, 4):
            positive[0] += check_host(g, 2, b, k, True)
            total[0] += 1
        for a in (3, 4):
            if a * (k - 1) <= len(g) - 1 and a < len(g):
                positive[1] += check_host(g, a, a + 2, k)
                total[1] += 1
    if not all(0 < x < y for x, y in zip(positive, total, strict=True)):
        raise RuntimeError("Both outcomes required for each test")
    print("edge, cut tests", total, "blue embeddings", positive)


if __name__ == "__main__":
    main()
