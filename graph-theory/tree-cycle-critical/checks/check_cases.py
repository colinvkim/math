"""Exhaustive boundary tests on 4, 6 and 8 vertices, with an independent matcher."""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb

import networkx as nx


def require(ok, *context):
    if not ok:
        raise ValueError(context)


def atlas_reps(order):
    """Mark every labelled graph in each orbit. The union must be exact."""
    bits = [[0] * order for _ in range(order)]
    for i, (x, y) in enumerate(combinations(range(order), 2)):
        bits[x][y] = bits[y][x] = 1 << i
    seen = bytearray(1 << comb(order, 2))
    for graph in nx.graph_atlas_g():
        if len(graph) != order:
            continue
        edges = list(graph.edges())
        orbit = {sum(bits[p[x]][p[y]] for x, y in edges) for p in permutations(range(order))}
        for code in orbit:
            require(not seen[code], order, code)
            seen[code] = 1
        yield graph
    require(all(seen), "atlas misses a labelled graph", order)


def masks(graph):
    return tuple(sum(1 << w for w in graph[v]) for v in range(len(graph)))


def candidates(order):
    if order < 8:
        for graph in atlas_reps(order):
            yield masks(graph)
        return
    # Delete one vertex from any graph of order eight. Relabel the rest to
    # its representative, then restore the deleted vertex with any neighborhood.
    for graph in atlas_reps(7):
        base = masks(graph)
        for mask in range(128):
            yield (*[d | ((mask >> i & 1) << 7) for i, d in enumerate(base)], mask)


def all_trees(n):
    trees = list(nx.nonisomorphic_trees(n))
    for code in product(range(n), repeat=n - 2):
        tree = nx.from_prufer_sequence(code)
        require(sum(nx.is_isomorphic(tree, t) for t in trees) == 1, "tree coverage", code)
    return trees


def contains_tree(red, tree):
    root = max(tree, key=tree.degree)
    edges = list(nx.bfs_edges(tree, root))
    image = [0] * len(tree)

    def extend(k, used):
        if k == len(edges):
            return True
        parent, child = edges[k]
        unused = red[image[parent]] & ~used
        while unused:
            bit = unused & -unused
            image[child] = bit.bit_length() - 1
            if extend(k + 1, used | bit):
                return True
            unused ^= bit
        return False

    for v, row in enumerate(red):
        if row.bit_count() >= tree.degree[root]:
            image[root] = v
            if extend(0, 1 << v):
                return True
    return False


def has_cycle(blue, length):
    def extend(start, last, count, allowed):
        if count == length:
            return bool(blue[last] & (1 << start))
        choices = blue[last] & allowed
        while choices:
            bit = choices & -choices
            if extend(start, bit.bit_length() - 1, count + 1, allowed ^ bit):
                return True
            choices ^= bit
        return False

    n = len(blue)
    return any(extend(v, v, 1, (1 << n) - (2 << v)) for v in range(n - length + 1))


def reference(rows, pattern):
    host = nx.empty_graph(len(rows))
    host.add_edges_from((u, v) for u, v in combinations(host, 2) if rows[u] & (1 << v))
    return nx.isomorphism.GraphMatcher(host, pattern).subgraph_is_monomorphic()


def boundary(n):
    order = 2 * n - 2
    full = (1 << order) - 1
    trees = [(t, min(map(len, nx.bipartite.sets(t)))) for t in all_trees(n)]
    counts = Counter()
    for i, blue in enumerate(candidates(order)):
        counts["representatives_or_extensions"] += 1
        red = tuple(full ^ row ^ (1 << v) for v, row in enumerate(blue))
        across = blue[0]
        balanced = across.bit_count() == n - 1 and all(
            row == (full ^ across if across >> v & 1 else across) for v, row in enumerate(blue)
        )
        independent = order <= 6 or i % 991 == 0
        if independent:
            counts["reference_graphs"] += 1
            for m in range(3, order + 1):
                require(has_cycle(blue, m) == reference(blue, nx.cycle_graph(m)), "cycle", blue, m)
        for tree, a in trees:
            present = contains_tree(red, tree)
            if independent:
                require(present == reference(red, tree), "tree", red, tree.edges())
            if present:
                continue
            counts["absent_tree_pairs"] += 1
            for m in range(3, 2 * n - a):
                actual = not has_cycle(blue, m)
                require(
                    actual == (m % 2 == 1 and balanced), "obstruction", n, tree.edges(), blue, m
                )
                counts["length_tests"] += 1
                counts["obstructions"] += actual
    require(counts["obstructions"] > 0, "vacuous", n)
    print("Tree order", n, dict(sorted(counts.items())))


def tie():
    # P6 at m=9 has a tie at order ten. A bridge cannot create a cycle.
    path = nx.path_graph(6)
    cycle = nx.cycle_graph(9)
    for bridge in (False, True):
        graph = nx.disjoint_union(nx.complete_graph(8), nx.complete_graph(2))
        if bridge:
            graph.add_edge(0, 8)
        require(not reference(masks(graph), cycle), "blue cycle", bridge)
        require(not reference(masks(nx.complement(graph)), path), "red path", bridge)
    print("P6 versus C9 tie confirmed with and without a blue bridge")


if __name__ == "__main__":
    for n in (3, 4, 5):
        boundary(n)
    tie()
