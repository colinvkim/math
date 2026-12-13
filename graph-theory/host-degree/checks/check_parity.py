"""Finite stress tests for the exceptional double stars. No asymptotic inference."""

from collections import Counter
from itertools import combinations

import networkx as nx

if not __debug__:
    raise RuntimeError("run this check without -O")


def parameter_checks():
    groups = Counter()
    table = []
    for q in range(5, 181, 2):
        m = q - 1
        for delta in range(2, q - 1, 2):
            w = delta - 1
            exterior = m - w
            for d in range(2, delta + 1):
                j = q - delta - d
                h = delta + d - 1
                if j < 0 or q > 2 * h or 3 * w < 2 * h - 1 or w < exterior:
                    continue
                if q >= 5 * d or (exterior - 1) ** 2 >= delta * (j + 1):
                    continue
                assert (d - 3 - j) ** 2 + (j - 3) ** 2 < 16
                if d == 2:
                    assert w >= 3
                    groups["regular"] += 1
                    continue
                assert 2 * (w + 2) - h >= 2 * d
                if delta >= 3 * d:
                    c = m - d + 1
                    assert c >= exterior + 2 * d
                    assert (exterior + d) + d - 1 < c
                    groups["large center"] += 1
                    continue
                if m == 2 * exterior:
                    assert (d, delta, q) == (3, 6, 11)
                    groups["equal"] += 1
                    continue
                assert m > 2 * exterior and w - exterior + 2 >= d
                # Compute both cuts directly, before their algebraic simplifications.
                first = min(
                    exterior * (w + 2 - exterior)
                    - 2 * (t - a - 1)
                    - (w - a - 1) * (d - 1)
                    - a * exterior
                    for t in range(1, d)
                    for a in range(t)
                )
                second = min(
                    b * (w + 2 - b) - 2 * t - (m - b - 1) * (b - j)
                    for t in range(1, d)
                    for b in range(j + 1, exterior - 1)
                )
                # Choose a high member adjacent to a low for the strict improvement.
                assert first > 0 or second + 2 > 0
                table.append((d, delta, q, first, second))
                groups["cuts"] += 1
    assert groups == {"regular": 2, "large center": 19, "equal": 1, "cuts": 7}
    assert sorted(table) == [
        (3, 6, 9, 2, -4),
        (3, 8, 11, 4, -4),
        (3, 8, 13, 5, 6),
        (4, 10, 15, 2, -2),
        (4, 10, 17, -4, 4),
        (5, 14, 21, -1, 0),
        (5, 14, 23, -9, 6),
    ]
    return dict(groups)


def fill_high(rows, i, end):
    """Complete the graph on the highs by exact degree, with no union pruning."""
    if i == end:
        yield rows
        return
    need = 6 - rows[i].bit_count()
    if need < 0 or need > end - i - 1:
        return
    for subset in combinations(range(i + 1, end), need):
        new = rows.copy()
        for j in subset:
            new[i] |= 1 << j
            new[j] |= 1 << i
        yield from fill_high(new, i + 1, end)


def few_lows():
    # Each low in a cluster has at least one high red neighbor and hence
    # at most one red exit, by the union cap. With one or two lows,
    # every low has an exit by the parity of the red degree sum.
    checked = 0
    for n in range(7, 11):
        for lows in [1, 2]:
            for joined in range(lows):
                width = 4 - joined
                first = list(range(lows, lows + width))
                # Up to permutations of the highs the overlap is the only choice.
                for t in range(width + 1) if lows == 2 else [0]:
                    if lows + lows * width - t > n:
                        continue
                    rows = [0] * (n + lows)
                    for u in range(lows):
                        neigh = (
                            first
                            if u == 0
                            else first[:t] + list(range(lows + width, lows + 2 * width - t))
                        )
                        for v in [*neigh, n + u]:
                            rows[u] |= 1 << v
                            rows[v] |= 1 << u
                    if joined:
                        rows[0] |= 2
                        rows[1] |= 1
                    for g in fill_high(rows, lows, n):
                        assert [x.bit_count() for x in g[:n]] == [5] * lows + [6] * (n - lows)
                        unions = [
                            (g[x] | g[y]).bit_count()
                            for x, y in combinations(range(n), 2)
                            if y >= lows and g[x] & (1 << y)
                        ]
                        assert max(unions) >= 9, (n, lows, joined, t, g)
                        checked += 1
    assert checked > 0
    return checked


def partitions(vertices):
    if not vertices:
        yield []
        return
    x = vertices[0]
    for rest in partitions(vertices[1:]):
        yield [{x}, *rest]
        for i in range(len(rest)):
            yield [*rest[:i], rest[i] | {x}, *rest[i + 1 :]]


def density_test():
    tested = better = 0
    for graph in nx.graph_atlas_g():
        if not 2 <= len(graph) <= 6:
            continue
        maximal = list(nx.find_cliques(nx.complement(graph)))
        for parts in partitions(list(graph)):
            owner = {v: i for i, part in enumerate(parts) for v in part}
            # Direct reference. From each maximal independent set we can
            # keep exactly one vertex of each represented part.
            best = max(len({owner[x] for x in independent}) for independent in maximal)
            cross = {v: sum(owner[u] != owner[v] for u in graph[v]) for v in graph}
            bound = max(1, max(cross.values()))
            unit = 2 * bound**2
            weight = sum(min(unit, sum(2 * bound - cross[x] for x in part)) for part in parts)
            bare = sum(min(unit, bound * len(part)) for part in parts)
            assert weight <= best * unit
            better += int((weight + unit - 1) // unit > (bare + unit - 1) // unit)
            tested += 1
    assert better
    return tested, better


def cut_pruning():
    # A cycle with one direct triangular leaf at every cut models the
    # obstruction to removing arbitrary eligible leaves simultaneously.
    tested = split = 0
    for n in range(5, 18, 2):
        graph = nx.cycle_graph(n)
        for v in range(n):
            graph.add_edges_from(combinations([v, n + 2 * v, n + 2 * v + 1], 2))
        for chosen in combinations(range(n), 3):
            gone = {x for v in chosen for x in (v, n + 2 * v, n + 2 * v + 1)}
            connected = nx.is_connected(graph.subgraph(set(graph) - gone))
            contiguous = any((v + 1) % n in chosen and (v + 2) % n in chosen for v in chosen)
            assert connected == contiguous
            tested += 1
            split += int(not connected)
        # A single indirect branch is permitted before three consecutive
        # direct attachments must exist.
        for missing in range(n):
            assert any(all((x + j) % n != missing for j in range(3)) for x in range(n))
    assert split
    return tested, split


if __name__ == "__main__":
    print("parity cases", parameter_checks())
    print("few-low cluster graphs", few_lows())
    print("partition tests, strict rounding gains", density_test())
    print("terminal triples, disconnected remainders", cut_pruning())
