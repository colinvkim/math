"""All three-colourings through six vertices up to relabeling the red edges."""

from itertools import combinations, permutations

import networkx as nx

if not __debug__:
    raise RuntimeError("run this check without -O")


def contains(graph, tree):
    # A literal injection, independent of the reductions in the paper.
    edges = tuple(tree.edges)
    return any(
        all(graph.has_edge(image[a], image[b]) for a, b in edges)
        for image in permutations(range(len(graph)), len(tree))
    )


def best_degrees(red):
    """Maximum possible host minimum degree for every forbidden blue clique."""
    order = len(red)
    options = list(nx.non_edges(red))
    present = [red.degree(i) for i in range(order)]
    adjacency = [0] * order
    best = [-1] * (order + 1)
    count = 0

    def clique_size(vertices):
        if not vertices:
            return 0
        bit = vertices & -vertices
        i = bit.bit_length() - 1
        return max(
            clique_size(vertices ^ bit),
            1 + clique_size(vertices & adjacency[i]),
        )

    def visit(index):
        nonlocal count
        if index == len(options):
            count += 1
            clique = clique_size((1 << order) - 1)
            best[clique] = max(best[clique], min(present))
            return
        visit(index + 1)
        a, b = options[index]
        for u, v in ((a, b), (b, a)):
            present[u] += 1
            adjacency[u] |= 1 << v
        visit(index + 1)
        for u, v in ((a, b), (b, a)):
            present[u] -= 1
            adjacency[u] ^= 1 << v

    visit(0)
    assert count == 1 << len(options)
    return [max(best[:m], default=-1) for m in range(order + 1)], count


def atlas():
    graphs = nx.graph_atlas_g()
    by_order = {n: [g for g in graphs if len(g) == n] for n in range(2, 7)}
    assert [len(v) for v in by_order.values()] == [2, 4, 11, 34, 156]
    rows = 0
    for order, choices in by_order.items():
        for red in choices:
            maxima, count = best_degrees(red)
            rows += count
            red.graph["best"] = maxima
            assert maxima[2] == min(dict(red.degree).values())
            assert red.number_of_nodes() == order
    total = path_checks = reductions = failures = 0
    for n, trees in by_order.items():
        for tree in filter(nx.is_tree, trees):
            avoiding = {
                order: [red for red in choices if not contains(red, tree)]
                for order, choices in by_order.items()
                if order >= n
            }
            delta = max(dict(tree.degree).values())
            for order, choices in avoiding.items():
                for m in range(2, order + 1):
                    if order <= (n - 1) * (m - 1):
                        continue
                    total += 1
                    exact = 1 + max(red.graph["best"][m] for red in choices)
                    q = (order + m - 2) // (m - 1)
                    k = (order - 1) // ((m - 1) * (n - 1))
                    level = q // (k + 1)
                    one = 1 + max(min(dict(red.degree).values()) for red in avoiding[q])
                    assert level <= one <= n - 1
                    assert exact >= order - q + one
                    if delta <= 2:
                        path_checks += 1
                        assert exact == order - q + level
                    leaves = max(sum(tree.degree(y) == 1 for y in tree[x]) for x in tree)
                    if leaves >= n - 1 - one and (k >= 2 or q >= 5 * (n - 1 - one)):
                        reductions += 1
                        assert exact == order - q + one
                    # Use the larger of the two proposed bounds, regardless of parity.
                    if exact > order - q + max(level, delta):
                        failures += 1
    assert path_checks and reductions and failures
    return rows, total, path_checks, reductions, failures


def witness():
    # Check the literal counterexample for several clique sizes without
    # assuming where a hypothetical red copy places its bipartition.
    tree = nx.path_graph(5)
    tree.add_edge(1, 5)
    for m in range(2, 6):
        red = nx.disjoint_union_all([nx.complete_bipartite_graph(3, 3) for _ in range(m - 1)])
        blue = nx.complete_multipartite_graph(*([6] * (m - 1)))
        assert not set(blue.edges) & set(red.edges)
        assert min(red.degree(x) + blue.degree(x) for x in red) == len(red) - 3
        assert max(map(len, nx.find_cliques(blue))) == m - 1
        for cc in nx.connected_components(red):
            assert not contains(nx.convert_node_labels_to_integers(red.subgraph(cc)), tree)
        if m == 2:
            assert not any(
                all(blue.has_edge(u, v) for u, v in combinations(xs, 2))
                for xs in combinations(blue, m)
            )
    return m - 1


if __name__ == "__main__":
    print("colorings, tree instances, paths, transfers, strict failures", atlas())
    print("explicit unbalanced examples", witness())
