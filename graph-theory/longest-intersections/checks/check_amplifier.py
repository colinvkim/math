"""Independent finite tests for the three-path theorem in NOTES.md.

Check every local edge subset, then check whole small weighted graphs without
using their decomposition. In the reverse direction construct ten cycles on
all short inclusion-minimal double covers obeying the ear endpoint conditions.
"""

from collections import Counter
from itertools import combinations_with_replacement, product

import networkx as nx


def require(condition, data):
    if not condition:
        raise ValueError(data)


def weights(row, col):
    ins = ("UV", "UV", "LV", "LU", "")[row]
    outs = ("UV", "UV", "RV", "RU", "")[col]
    outer = Counter(ins + outs)
    edges = {"LU": 3, "UC": 1, "CB": 2, "BV": 1, "VR": 3, "LB": 0, "CR": 0}
    for flags in product((0, 1), repeat=len(edges)):
        selected = [e for e, used in zip(edges, flags) if used]
        graph = nx.Graph()
        graph.add_nodes_from("LUCBVR")
        graph.add_edges_from(tuple(e) for e in selected)
        if any(graph.degree[v] + outer[v] not in (0, 2) for v in graph):
            continue
        if row == 1 and graph.degree["L"] != 0:
            continue
        if col == 0 and graph.degree["R"] != 0:
            continue
        if col == 1 and graph.degree["R"] != 2:
            continue
        contacts = [
            (len(set(ins) & comp), len(set(outs) & comp))
            for comp in nx.connected_components(graph)
            if len(comp) > 1 or comp & set(ins + outs)
        ]
        expected = [(1, 1)] * 2 if ins and outs else [(len(ins), len(outs))]
        if contacts != expected:
            continue
        yield sum(edges[e] for e in selected)


def transitions():
    table = (
        (0, None, 5, 3, 8),
        (0, None, 1, 3, 4),
        (3, None, 4, 6, 7),
        (1, 5, 2, 4, 5),
        (4, 8, 5, 7, 8),
    )
    entry, exit_cost = (3, 7, 4, 6, 3), (3, 7, 4, 6, 7)
    for x, y in product(range(5), repeat=2):
        value = max(weights(x, y), default=None)
        require(table[x][y] == value, (x, y, value))
        if value is not None:
            require(value + entry[x] <= 4 + exit_cost[y], (x, y, value))
    print("Checked all 25 × 128 local edge sets against the table and potential.")


def weighted_graph(m):
    graph = nx.Graph()
    spine = ["a", 0]
    path_weights = [1]
    for i in range(m):
        u, c, b, v = [(letter, i) for letter in "UCBV"]
        spine.extend([u, c, b, v, i + 1])
        path_weights.extend([3, 1, 2, 1, 3])
        graph.add_edges_from([(i, b), (c, i + 1)], w=0)
    spine.append("b")
    path_weights.append(1)
    for rail in "UV":
        nx.add_path(graph, ["a"] + [(rail, i) for i in range(m)] + ["b"], w=0)
    for a, b, w in zip(spine, spine[1:], path_weights):
        require(not graph.has_edge(a, b), (a, b))
        graph.add_edge(a, b, w=w)
    require(len(spine) == len(graph) == 5 * m + 3, m)
    require(sum(path_weights) == 10 * m + 2, m)
    return graph


def whole_graph():
    for m in range(1, 5):
        graph = weighted_graph(m)
        require(nx.node_connectivity(graph) == 3, m)
        both = largest = 0
        for cyc in nx.simple_cycles(graph):
            weight = sum(graph[u][v]["w"] for u, v in zip(cyc, cyc[1:] + cyc[:1]))
            largest = max(largest, weight)
            if "a" in cyc and "b" in cyc:
                both = max(both, weight)
        require(both == largest == 4 * m + 4, (m, both, largest))
        print(f"{m} pieces, maximum through both ends {both}, unrestricted {largest}.")


def covers(n):
    """Indices 0..n, at most one internal start and one internal end.

    There must be two starts at 0 and two ends at n. Try all such covers.
    At start x the coverage of x cannot be changed by any future ear.
    """
    def extend(x, arcs):
        if sum(s < x < t for s, t in arcs) < 2:
            return
        if x == n - 1:
            if sum(t == n for _, t in arcs) != 2:
                return
            tight = [j for j in range(1, n) if sum(s < j < t for s, t in arcs) == 2]
            if all(any(s < j < t for j in tight) for s, t in arcs):
                yield arcs
            return
        yield from extend(x + 1, arcs)
        for y in range(x + 2, n + 1):
            if sum(t == y for _, t in arcs) < 1 + (y == n):
                yield from extend(x + 1, arcs + [(x, y)])

    for t, u in combinations_with_replacement(range(2, n + 1), 2):
        if t != u or t == n:
            yield from extend(1, [(0, t), (0, u)])


def schedule(n, arcs):
    live = [0, 1]
    arches = []
    remaining = set(range(2, len(arcs)))
    for j in range(1, n):
        for k in (0, 1):
            if arcs[live[k]][1] == j:
                avail = [i for i in remaining if arcs[i][0] < j < arcs[i][1]]
                require(avail, (n, arcs, live, j))
                i = max(avail, key=lambda i: arcs[i][0])
                remaining.remove(i)
                live[k] = i
                arches.append((arcs[i][0], j, k + 1, i))
    require(not remaining and all(arcs[i][1] == n for i in live), arcs)
    arches.sort()
    while arches:
        left, right, rail, ear = arches.pop(0)
        inner = arches.pop(0) if arches and arches[0][0] < right else None
        if inner:
            x, y, other, _ = inner
            require(left < x < y < right and other != rail, (arcs, inner))
        require(not arches or arches[0][0] >= right, (arcs, arches))
        yield left, right, rail, ear, inner


def spine(l, r):
    return [(j, j + 1) for j in range(min(l, r), max(l, r))]


def ten_cycles(n, arcs):
    """Give each ear a private midpoint and check the actual edge unions."""
    def ear(i):
        a, b = arcs[i]
        return [(a, -1 - i), (-1 - i, b)]

    pairs = [(1, 2), (0, 1), (0, 2)]
    groups = {pair: [[] for _ in range(2 if 0 not in pair else 4)] for pair in pairs}
    for pair, copies in groups.items():
        for edges in copies:
            for label in pair:
                if label:
                    edges.extend(ear(label - 1))

    last = 0
    expected = [8] * n
    for l, r, outer, next_ear, inner in schedule(n, arcs):
        expected[l:r] = [4] * (r - l)
        labels = [(1, 2), (0, outer), (0, 3 - outer)]
        in_pos = {0: l, outer: r}
        out_pos = {0: r, outer: l}
        following = {outer: next_ear}
        if inner:
            x, y, label, idx = inner
            in_pos[label], out_pos[label], following[label] = y, x, idx
            table = ((0, 1, 1), (1, 3, 0), (1, 0, 3))
        else:
            table = ((1, 0, 1), (0, 4, 0), (1, 0, 3))
        new_groups = {pair: [] for pair in pairs}
        for before, row in zip(labels, table):
            choices = []
            for after, count in zip(labels, row):
                if not count:
                    continue
                a = sorted(in_pos[i] for i in before if i in in_pos)
                b = sorted(out_pos[i] for i in after if i in out_pos)
                require(len(a) == len(b), (arcs, before, after))
                extra = []
                for p, q in zip(a, b):
                    extra.extend(spine(p, q))
                for label in after:
                    if label in following:
                        extra.extend(ear(following[label]))
                choices.extend([(l in a + b, after, extra)] * count)
            current = groups[before]
            require(len(current) == len(choices), (arcs, before))
            if 0 not in before:
                current.sort(key=lambda edges: any(l in e for e in edges), reverse=True)
                choices.sort(key=lambda item: item[0])
            for edges, (_, after, extra) in zip(current, choices):
                if 0 in before:
                    edges.extend(spine(last, l))
                edges.extend(extra)
                new_groups[after].append(edges)
        groups, last = new_groups, r

    coverage = [0] * n
    for pair, copies in groups.items():
        require(len(copies) == (4 if 0 in pair else 2), arcs)
        for edges in copies:
            if 0 in pair:
                edges.extend(spine(last, n))
            adj = {}
            for a, b in edges:
                adj.setdefault(a, set()).add(b)
                adj.setdefault(b, set()).add(a)
                if a >= 0 and b >= 0:
                    coverage[a] += 1
            seen, queue = {0}, [0]
            for v in queue:
                for u in adj[v] - seen:
                    seen.add(u)
                    queue.append(u)
            require(n in seen and len(seen) == len(adj) == len(edges), (arcs, edges))
            require(all(len(xs) == 2 for xs in adj.values()), (arcs, edges))
    require(coverage == expected, (arcs, coverage, expected))


def vines():
    counts = []
    for n in range(2, 11):
        count = 0
        for arcs in covers(n):
            ten_cycles(n, arcs)
            count += 1
        counts.append(count)
    require(counts == [1, 2, 6, 22, 86, 341, 1355, 5385, 21401], counts)
    print(f"Checked {sum(counts)} minimal double covers for n=2…10, counts {counts}.")


if __name__ == "__main__":
    transitions()
    whole_graph()
    vines()
