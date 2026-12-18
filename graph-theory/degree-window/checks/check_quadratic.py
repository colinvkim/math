"""Independent finite checks for QUADRATIC. No unbounded assertion relies on this."""

from itertools import combinations

import networkx as nx
from tree_number import from_pairs, maximum, profile_number, threshold, tree_number


def require(condition, data):
    if not condition:
        raise AssertionError(data)


def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(1, min(n, cap) + 1):
        for tail in partitions(n - a, a):
            yield (a, *tail)


def check_maxima():
    count = 0
    first_seen = {}
    for k in range(1, 37):
        for large in (60 * k, 60 * k + 1):
            best = 0
            for a in partitions(k - 1, k):
                d = 0
                # Directly try all possible crossing budgets, removing the largest rows.
                for j in range(1, k):
                    residual = sum(max(0, b - j) for b in a[j:])
                    if residual >= 2 * j - 1:
                        d = j
                        first_seen.setdefault(d, k)
                m = 2 * large - 1 + 2 * d
                if not d and (large % 2 or (a and a[0] >= 3)):
                    m += 1
                require(m == profile_number(k, large, 0, a)["R"], (k, a, large))
                best = max(best, m)
                count += 1
            require(best == maximum(k, large)["maximum"], (k, best, large))
    for d, k in first_seen.items():
        require(k == threshold(d), (d, k))
    for d in range(1, 500):
        # Enumerate the two factors controlling the excess cells.
        s = min(a + (2 * d - 2) // a + 1 for a in range(1, 2 * d))
        require(threshold(d) == d * (d + s + 2), (d, s))
    return count


def brute_load(tree, root, padding):
    """All side assignments of the core. The extra leaves use spare crossing slots."""
    adj = [sum(1 << w for w in tree[v]) for v in range(len(tree))]
    k = sum(r % 2 == 0 for r in nx.single_source_shortest_path_length(tree, root).values())
    best = [len(tree) + padding + 1] * (k + 1)
    for away in range(1 << len(tree)):
        if away & (1 << root):
            continue
        cross = [
            (row & (~away if away & (1 << v) else away)).bit_count() for v, row in enumerate(adj)
        ]
        for d in range(max(cross), k + 1):
            load = len(tree) - away.bit_count() + max(0, padding - d + cross[root])
            best[d] = min(best[d], load)
    return best


def check_loads():
    checked = 0
    rooted = 0
    for n in range(2, 11):
        for tree in nx.nonisomorphic_trees(n):
            for root in tree:
                b = sum(r % 2 for r in nx.single_source_shortest_path_length(tree, root).values())
                k, w = n - b, b - tree.degree[root]
                if w >= k:
                    continue
                rooted += 1
                a = sorted((tree.degree[v] - 1 for v in tree[root]), reverse=True)
                large = max((2 * k * k + 2) // 3, 60 * k) + (n % 2)
                best = brute_load(tree, root, large - b)
                for d in range(w + 1, k + 1):
                    f = 1 + large - w - d + sum(max(0, i - d) for i in a[d:])
                    require(best[d] == f, (sorted(tree.edges), root, w, d, f, best))
                    checked += 1
                if rooted % 31 == 0:
                    padded = tree.copy()
                    padded.add_edges_from((root, n + i) for i in range(large - b))
                    got = tree_number(padded)
                    expect = profile_number(k, large, w, [u for u in a if u])
                    require(got == expect, (got, expect))
    return rooted, checked


def check_tie(large):
    u = list(range(large))
    v = list(range(large, 2 * large - 2))
    center = 2 * large - 2
    graph = nx.Graph()
    graph.add_edges_from(combinations(v, 2))
    graph.add_edges_from(combinations(u, 2))
    graph.add_edges_from((center, i) for i in u)
    for j, w in enumerate(v):
        graph.add_edge(w, j)
        graph.add_edge(w, j + 2)
    for i in u:
        graph.remove_edge(i, (i + 1) % large)
    half = (large - 4) // 2
    for i in range(2, half + 2):
        graph.remove_edge(i, i + half)
    require(graph.degree[center] == large, large)
    require(all(graph.degree[i] == large - 1 for i in u + v), large)
    require(all(len(set(graph[i]) - set(u) - {center}) < 3 for i in u), large)


def check_even_boundary():
    # Compare the first even L above the threshold with the last below.
    count = 0
    for m in (80, 97, 121, 164, 225):
        for extra in (0, 1):
            k = m + extra + 1
            boundary = (m - 1) * (m - 2)
            for large in (boundary, boundary + 2):
                a = [1 + extra] + [1] * (m - 1)
                got = profile_number(k, large, 0, a)
                require(got["R"] == 2 * large - int(large > boundary), got)
                tree = nx.star_graph(large)
                tree.add_edges_from((v + 1, large + v + 1) for v in range(m))
                if extra:
                    tree.add_edge(1, large + m + 1)
                require(tree_number(tree) == got, got)
                count += 1
            # Build only the sparse S to Y cut, checking both degree conditions.
            for large in (
                boundary,
                boundary - 2,
                2 * ((max(60 * k, (2 * k * k + 2) // 3) + 1) // 2),
            ):
                p = 1
                while p * (p - 1) < large - 1:
                    p += 1
                row = [set() for _ in range(large - 1)]
                for j in range(p):
                    for u in range(j * (p - 1), (j + 1) * (p - 1)):
                        row[u % (large - 1)].add(j)
                require(p < m and {len(r) for r in row} == {1, 2}, (large, m, p))
                # Each root in Y needs a distinct position in S minus the
                # center's neighbors, and there are at most two other roots.
                for r in row:
                    if len(r) == 2:
                        require(m - len(r) > p - len(r), (large, m, p))
    return count


def check_rejections():
    for edges in ([], [[0, 0]], [[1, 2], [2, 1]], [[0, 1], [2, 3]], [[1, 2]], [1, 2]):
        try:
            from_pairs(edges)
        except ValueError:
            continue
        raise AssertionError(edges)


if __name__ == "__main__":
    print(f"{check_maxima()} partition/parity cases, thresholds through d=499")
    roots, loads = check_loads()
    print(f"{loads} crossing budgets on {roots} rooted trees with added leaves")
    for size in (240, 400):
        check_tie(size)
    print(f"{check_even_boundary()} even thresholds and 30 sparse cuts passed")
    check_rejections()
    print("Parity witnesses and rejection tests passed.")
