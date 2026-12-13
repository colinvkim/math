"""Independent exact tests. No theorem here depends on this enumeration.

The representatives come from the NetworkX Atlas. Verify their coverage
by generating every labelled graph in each orbit and checking the union.
NetworkX cycle and copy searches are compared with elementary enumeration.
"""

from collections import Counter
from itertools import combinations, permutations
from math import comb

import networkx as nx


def require(ok, *context):
    if not ok:
        raise ValueError(context)


def orbit_size_and_mark(graph, seen):
    n = len(graph)
    bit = [[0] * n for _ in range(n)]
    for i, (u, v) in enumerate(combinations(range(n), 2)):
        bit[u][v] = bit[v][u] = 1 << i
    edges = list(graph.edges())
    orbit = {sum(bit[p[u]][p[v]] for u, v in edges) for p in permutations(range(n))}
    for code in orbit:
        require(not seen[code], n, edges, "duplicate representative")
        seen[code] = 1
    return len(orbit)


def cyclic_edges(order):
    return zip(order, order[1:] + order[:1], strict=True)


def circuits(graph):
    """One copy per undirected circuit. Start at the least vertex."""
    for m in range(3, len(graph) + 1):
        for u in range(len(graph) - m + 1):
            for tail in permutations(range(u + 1, len(graph)), m - 1):
                if tail[0] < tail[-1]:
                    c = (u, *tail)
                    if all(v in graph[w] for v, w in cyclic_edges(c)):
                        yield c


def tree_copy(red, tree):
    edges = tuple(tree.edges())
    naive = any(all(p[u] in red[p[v]] for u, v in edges) for p in permutations(red, len(tree)))
    solver = nx.isomorphism.GraphMatcher(red, tree).subgraph_is_monomorphic()
    require(naive == solver, "copy mismatch", edges, red.edges())
    return naive


def smaller(tree):
    sides = nx.bipartite.sets(tree)
    return min(map(len, sides))


def inspect_cycle(blue, c, dense, counts):
    """These assertions refer to a particular longest cycle, not just its length."""
    size = len(c)
    inside, outside = set(c), set(blue) - set(c)
    seen_pairs = set()
    degree = {v: len(inside.intersection(blue[v])) for v in c}
    nxt = dict(cyclic_edges(c))
    attach = {x: inside.intersection(blue[x]) for x in outside}
    for u, v in cyclic_edges(c):
        for x in outside.intersection(blue[u]):
            for y in outside.intersection(blue[v]):
                require(x != y and y not in blue[x], "insertion", c, x, y)
                require((x, y) not in seen_pairs, "reconnection", c, x, y)
                seen_pairs.add((x, y))
    for x, neighbors in attach.items():
        require(2 * len(neighbors) <= size, "consecutive", c, x)
        for u, v in combinations(neighbors, 2):
            require(degree[nxt[u]] + degree[nxt[v]] <= size, "successors", c, x, u, v)
    if size >= 4:
        for x, y in combinations(outside, 2):
            if outside.intersection(blue[x], blue[y]):
                require(2 * (len(attach[x]) + len(attach[y])) <= size, "packing", x, y, c)
                counts["packing"] += 1
    counts["longest"] += 1
    if not dense or size <= len(outside):
        return
    if size >= 4:
        require(2 * sum(degree.values()) > size**2, "internal density", c)
    # Take the largest admissible a, simultaneously testing all smaller values.
    a = min(len(outside), (size - 1) // 2)
    for d in range(2, len(outside) + 1):
        for parents in combinations(outside, d):
            q = len(inside.difference(*(attach[x] for x in parents)))
            require((d - 1) * (q + 1) >= a, "common neighbors", c, parents)
            counts["families"] += 1


def main():
    # Each shape through order four. At N <= 7, 2n-1 <= N forces n <= 4.
    trees = [t for n in range(2, 5) for t in nx.nonisomorphic_trees(n)]
    require([len(t) for t in trees] == [2, 3, 4, 4], "tree orders")
    require(sorted(smaller(t) for t in trees) == [1, 1, 1, 2], "tree shapes")
    seen = [bytearray(1 << comb(n, 2)) for n in range(8)]
    avoided = set()
    counts = Counter()
    for blue in nx.graph_atlas_g():
        N = len(blue)
        multiplicity = orbit_size_and_mark(blue, seen[N])
        counts["labeled"] += multiplicity
        counts["representatives"] += 1
        if N < 2:
            continue
        cycles = list(circuits(blue))
        spectrum = Counter(map(len, cycles))
        require(
            spectrum == Counter(map(len, nx.simple_cycles(blue))), "cycle mismatch", blue.edges()
        )
        longest = max(spectrum, default=0)
        dense = 4 * blue.number_of_edges() >= N * (N + 1)
        if dense and N >= 3:
            require(set(spectrum) == set(range(3, longest + 1)), "spectrum", blue.edges())
        for c in cycles:
            if len(c) == longest:
                inspect_cycle(blue, c, dense, counts)
        red = nx.complement(blue)
        for tid, tree in enumerate(trees):
            n, a = len(tree), smaller(tree)
            if n > N or tree_copy(red, tree):
                continue
            if 2 * n - 1 <= N:
                require(dense and N - longest < a, "circumference", N, tid, blue.edges())
                counts["tree_free"] += 1
            for m in range(3, 9):
                if m not in spectrum:
                    bound = max(2 * n - 1, m + a - 1)
                    require(N < bound, "upper", tid, m, N, blue.edges())
                    avoided.add((tid, m, N))
    for N, codes in enumerate(seen):
        require(all(codes), "missing labeled graph", N)
    for tid, tree in enumerate(trees):
        n, a = len(tree), smaller(tree)
        for m in range(3, 9):
            k = max(2 * n - 1, m + a - 1) - 1
            if k <= 7 and (m % 2 or m >= 2 * n - a):
                require((tid, m, k) in avoided, "lower", tid, m, k)
                counts["extremal"] += 1
    require(counts["representatives"] == 1253, counts)
    print("Atlas through 7 vertices", dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
