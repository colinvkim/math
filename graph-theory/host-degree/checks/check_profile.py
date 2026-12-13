"""Compare the split formula with explicit placements and test its parity jump."""

from collections import defaultdict
from itertools import combinations

import networkx as nx
from check_stars import direct, polygon

if not __debug__:
    raise RuntimeError("run this check without -O")


def atlas():
    # Compute mu on the atlas itself. For the actual tree thresholds use
    # the complements, with direct leaf assignments even for repeated orders.
    mu = defaultdict(lambda: 99)
    truth = defaultdict(int)
    choices = 0
    for graph in nx.graph_atlas_g():
        q = len(graph)
        if q < 4:
            continue
        cap = max(dict(graph.degree).values())
        common = min(
            (len(set(graph[x]) & set(graph[y])) for x, y in nx.non_edges(graph)),
            default=q,
        )
        host = nx.complement(graph)
        for n in range(4, q + 1):
            if common >= q - n + 1:
                mu[q, n] = min(mu[q, n], cap)
            for large in range((n + 1) // 2, n - 1):
                choices += 1
                if not direct(n, large, host):
                    row = q, n, large
                    truth[row] = max(truth[row], min(dict(host.degree).values()) + 1)
    parities = 0
    for (q, n, large), value in truth.items():
        drop = q % 2 and large % 2 == 0 and (q - large - 1) ** 2 < large * (q - n + 1)
        parities += drop
        assert 0 < mu[q, n] < q
        assert value == max(q - mu[q, n], large - drop)
    assert parities and set(q for q, _, _ in truth) == set(range(4, 8))
    return choices, len(truth), parities


def transition(u):
    # Construct the complement in the d=4 case, labelling the side
    # containing the high vertex last. The residual graph is cubic
    # before removing two edges. Try both d=3 and d=4 in this one host.
    q, large = 4 * u - 1, 2 * u
    other = large - 2
    holes = polygon(large, 3)
    holes.remove_edges_from([(0, 1), (2, 3)])
    for i in range(other):
        holes.add_edge(q - 1, large + i)
        for j in range(other):
            holes.add_edge(large + i, (i * other + j) % large)
    red = nx.complement(holes)
    assert set(red) == set(range(q))
    assert [v for v, degree in red.degree if degree == large] == [q - 1]
    assert min(dict(red.degree).values()) == large - 1
    assert all(red.degree(v) == large - 1 for v in range(q - 1))
    assert direct(large + 3, large, red) and not direct(large + 4, large, red)
    assert large * (large - 4) <= other**2 < large * (large - 3)
    assert other * (other - 1) < large * (large - 4)


def odd_lower(a, b):
    # The odd-a construction used to identify the two-color star factor.
    first, second = list(range(a + 1)), list(range(a + 1, 2 * a))
    root = 2 * a
    red = nx.Graph()
    red.add_edges_from(combinations(first + [root], 2))
    red.add_edges_from(combinations(second, 2))
    red.remove_edges_from(polygon(a - 1, 3).edges)
    red.remove_edge(a - 1, a)
    for i, y in enumerate(second):
        red.add_edges_from([(i, y), ((i + 1) % (a - 1), y)])
    assert list(sorted(dict(red.degree).values())) == [a] * (2 * a) + [a + 1]
    assert max(dict(nx.complement(red).degree).values()) == a
    assert not direct(a + b + 2, a + 1, red)


if __name__ == "__main__":
    print("embeddings, profile rows and parity cases", atlas())
    for u in range(4, 17):
        transition(u)
    cases = [(a, b) for a in range(7, 24, 2) for b in range(3, a // 2 + 1)]
    for a, b in cases:
        odd_lower(a, b)
    print("13 parity transitions and", len(cases), "odd lower constructions")
