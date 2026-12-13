"""Check the independent obstructions to a smaller uniform threshold and exterior."""

from itertools import combinations

import networkx as nx


def check_grid(q):
    board = [(i, j) for i in range(q) for j in range(q)]
    h = nx.Graph()
    h.add_nodes_from(board)
    h.add_edges_from((u, v) for u, v in combinations(board, 2) if u[0] == v[0] or u[1] == v[1])
    if not nx.is_connected(h) or set(dict(h.degree).values()) != {2 * (q - 1)}:
        raise ValueError(("rook graph", q))
    if not all(set(h[u]).intersection(h[v]) for u, v in combinations(board, 2)):
        raise ValueError(("missing common neighbor", q))
    m = q * q
    red = nx.disjoint_union(nx.star_graph(m // 2 - 1), nx.star_graph(m // 2 - 1))
    blue = nx.complement(red)
    large = [v for v in red if 4 * red.degree[v] > m]
    if len(large) != 2 or set(blue[large[0]]).intersection(blue[large[1]]):
        raise ValueError(("centers", q))
    if nx.isomorphism.GraphMatcher(red, nx.path_graph(4)).subgraph_is_monomorphic():
        raise ValueError(("red path", q))
    return m * (m - 1) // 2


def check_lower(tree, d):
    a = min(map(len, nx.bipartite.sets(tree)))
    n = len(tree)
    m = (d - 1) * (n - 1) - a + 1
    if m < d:
        return False
    red = nx.disjoint_union_all(nx.complete_graph(n - 1) for _ in range(d - 1))
    if len(red) != m + a - 1 or max(map(len, nx.connected_components(red))) >= n:
        raise ValueError(("red order", n, d, a))
    blue = nx.complement(red)
    # Every color class of this independent coloring is red-complete.
    if any(len(group) > d - 1 for group in nx.find_cliques(blue)):
        raise ValueError(("blue clique", n, d))
    h = nx.complete_graph(d)
    h.add_edges_from((i - 1, i) for i in range(d, m))
    if (
        not nx.is_connected(h)
        or len(h) != m
        or max(dict(h.degree).values()) > d
        or any(not h.has_edge(u, v) for u, v in combinations(range(d), 2))
    ):
        raise ValueError(("wrong large graph", n, d, a))
    return True


if __name__ == "__main__":
    count = sum(
        check_lower(tree, d)
        for d in range(3, 6)
        for n in range(3, 8)
        for tree in nx.nonisomorphic_trees(n)
    )
    print(
        "clique constructions", count, "rook pairs", sum(check_grid(q) for q in (4, 6, 8, 12, 16))
    )
