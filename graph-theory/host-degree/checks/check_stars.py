"""Check the two tree obstructions and the exceptional parity construction."""

from itertools import combinations, product

import networkx as nx

if not __debug__:
    raise RuntimeError("run this check without -O")


def polygon(n, degree):
    assert degree in range(n) and n * degree % 2 == 0
    graph = nx.empty_graph(n)
    for step in range(1, degree // 2 + 1):
        graph.add_edges_from((i, (i + step) % n) for i in range(n))
    if degree % 2:
        graph.add_edges_from((i, i + n // 2) for i in range(n // 2))
    assert set(dict(graph.degree).values()) == {degree}
    return graph


def can_embed(n, delta, graph):
    """Leaf union test, both orientations allowed."""
    for a, b in graph.edges:
        first, second = sorted((graph.degree(a), graph.degree(b)))
        if first < n - delta or second < delta:
            continue
        if len(graph[a].keys() | graph[b].keys()) >= n:
            return True
    return False


def direct(n, delta, graph):
    """Select the larger center's leaves first in every possible way."""
    for x in graph:
        for y in graph[x]:
            for leaves in combinations(set(graph[x]) - {y}, delta - 1):
                if len(set(graph[y]) - {x, *leaves}) >= n - delta - 1:
                    return True
    return False


def compare():
    count = 0
    for g in nx.graph_atlas_g():
        for n in range(4, len(g) + 1):
            for delta in range((n + 1) // 2, n - 1):
                assert direct(n, delta, g) == can_embed(n, delta, g)
                count += 1
    return count


def grid(u):
    n = u * u
    positions = list(product(range(u), repeat=2))
    red = nx.Graph()
    red.add_nodes_from(positions)
    for x, y in combinations(positions, 2):
        if set(zip(x, y, strict=True)).isdisjoint((v, v) for v in range(u)):
            red.add_edge(x, y)
    assert set(dict(red.degree).values()) == {(u - 1) ** 2}
    assert not can_embed(n, n // 2, red)
    count = 0
    for k in range(1, u // 2):
        q = k * (n - 1) + 1
        assert (u - 1) ** 2 >= max(n // 2, q // (k + 1))
        if u <= 8:
            block = nx.disjoint_union_all([red] + [nx.complete_graph(n - 1)] * (k - 1))
            assert len(block) == q
            assert min(dict(block.degree).values()) == (u - 1) ** 2
            assert not can_embed(n, n // 2, block)
        count += 1
    return count


def polarity(p):
    # Normalize the first nonzero coordinate to 1.
    points = [(1, x, y) for x, y in product(range(p), repeat=2)]
    points += [(0, 1, z) for z in range(p)] + [(0, 0, 1)]
    g = nx.Graph()
    g.add_nodes_from(points)
    for x, y in combinations(points, 2):
        if sum(a * b for a, b in zip(x, y, strict=True)) % p == 0:
            g.add_edge(x, y)
    assert nx.diameter(g) == 2
    mu = max(dict(g.degree).values())
    n = len(g)
    assert (mu - 1) ** 2 < n - 1 <= mu**2 and mu == p + 1
    assert n > max(6 * (mu - 1), mu * (mu + 1) // 2)
    red = nx.complement(g)
    assert min(dict(red.degree).values()) == n - mu - 1
    assert not can_embed(n, (n + 1) // 2, red)
    return n, mu


def parity(n, d):
    # Make the graph of missing pairs. The root is n-1.
    p = n - d
    length = (d - 1) ** 2
    assert 0 <= length - p < p and (length - p) % 2 == 0
    miss = polygon(p, d - 1)
    miss.add_edges_from((n - 1, j) for j in range(p, n - 1))
    for x in range(length):
        miss.add_edge(p + x // (d - 1), x % p)
    for x in range(0, length - p, 2):
        miss.remove_edge(x, x + 1)
    assert miss.degree(n - 1) == d - 1
    assert all(miss.degree(x) == d for x in range(n - 1))
    assert nx.eccentricity(miss, n - 1) == 2
    red = nx.complement(miss)
    assert min(dict(red.degree).values()) == n - d - 1
    assert not can_embed(n, n - d, red)


def parities():
    count = 0
    for d in (7, 9, 11, 13, 15, 17):
        for n in range(d * (d - 1) + 1, max(6 * d, (d + 1) * (d + 2) // 2), -2):
            # This construction tests its sufficient numerical assumptions
            # directly. It makes no assertion on the exact value of mu(n).
            parity(n, d)
            count += 1
    assert count
    return count


def degree_ranges():
    tests = switches = 0
    for e in range(1, 200):
        n = max(6 * e, (e + 1) * (e + 2) // 2) + 1
        for j in range(1, 2 * e + 1):
            assert (n - e - 1) * (j + 1) > (j + e) * (j + e - 1)
            tests += 1
        if n - 1 <= e**2:
            continue
        old = 0
        for k in range(1, 2 * n // e + 2):
            h = n - 1
            q = k * h + 1
            lower = q // (k + 1)
            assert (k + 1) * lower <= q < (k + 1) * (lower + 1)
            if old <= n - e - 1 < lower:
                switches += 1
            old = lower
    assert switches
    return tests, switches


if __name__ == "__main__":
    print("leaf choices vs unions", compare())
    print("balanced grid cases", sum(grid(u) for u in range(4, 16, 2)))
    print("polarity orders and degrees", [polarity(p) for p in (7, 11, 13, 17)])
    print("parity constructions", parities())
    print("component inequalities and transitions", degree_ranges())
