"""Independent checks of Lemma 2 and the local circumference bound.

Enumerate the exterior and cyclic incidence data. Contacts need only be
specified by their nonempty neighborhoods in the exterior. For each such
list check all possible routes between every pair against the two arcs of
the smallest feasible cycle. Fan counts come from all vertex cuts, with
an independent flow check at smaller orders. No block estimates enter the
test of the conclusion.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product

import networkx as nx


def require(condition, *data):
    if not condition:
        raise ValueError(data)


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def distances(graph):
    """Longest simple paths between all vertex pairs, in edges."""
    adj = [sum(1 << v for v in graph[u]) for u in range(len(graph))]
    result = []
    for start in graph:
        best = [-1] * len(graph)

        @lru_cache(None)
        def extend(last, mask):
            best[last] = max(best[last], mask.bit_count() - 1)
            for nxt in vertices(adj[last] & ~mask):
                extend(nxt, mask | (1 << nxt))

        extend(start, 1 << start)
        result.append(tuple(best))
        extend.cache_clear()
    if len(graph) <= 6:
        for i, j in combinations(graph, 2):
            ref = max(len(path) - 1 for path in nx.all_simple_paths(graph, i, j))
            require(result[i][j] == result[j][i] == ref, graph.edges, i, j)
    return result


def marked(graph, counts):
    """All integral labels in the degree box and all possible extra marks."""
    if len(graph) < 3 or not nx.is_biconnected(graph):
        return
    dist = distances(graph)
    for x, y in combinations(graph, 2):
        d = dist[x][y]
        other = sorted(set(graph) - {x, y})
        parts = []
        for path in nx.all_simple_paths(graph, x, y):
            if len(path) == d + 1:
                for comp in nx.connected_components(graph.subgraph(set(graph) - set(path))):
                    contacts = set().union(*(set(graph[v]) for v in comp)) - comp
                    parts.append((comp, d - len(contacts - {x, y})))
        for flags in product((False, True), repeat=len(other)):
            chosen = {v for v, mark in zip(other, flags) if mark}
            marks = chosen | {x, y}
            for row in product(*(range(graph.degree[v] + 1) for v in other)):
                q = dict(zip(other, row))
                counts["label assignments"] += 1
                if any(
                    q[v] > sum(w in marks or q[w] >= q[v] for w in graph[v])
                    for v in other
                ):
                    continue
                counts["admissible assignments"] += 1
                detail = (list(graph.edges), x, y, chosen, q)
                require(sum(q[v] for v in chosen) <= d * len(chosen), *detail)
                for comp, cap in parts:
                    ws = chosen & comp
                    require(sum(q[v] for v in ws) <= cap * len(ws), *detail, comp)
                    counts["component checks"] += 1


def fan_order(graph, contacts):
    """Reference fan size via maximum internally disjoint paths to a new sink."""
    g = graph.copy()
    for index, mask in enumerate(contacts):
        z = len(graph) + index
        g.add_edge(z, -1)
        g.add_edges_from((v, z) for v in vertices(mask))
    return min(nx.node_connectivity(g, v, -1) for v in graph)


def feasible_cycle(contacts, costs):
    gaps = [costs[contacts[i - 1]][z] for i, z in enumerate(contacts)]
    length = sum(gaps)
    for i, u in enumerate(contacts):
        arc = 0
        for j in range(i + 1, len(contacts)):
            arc += gaps[j]
            require(costs[u][contacts[j]] <= min(arc, length - arc), contacts, gaps)
    return length


def check_graph(graph, counts):
    if len(graph) > 4:
        return
    n = len(graph)
    dist = distances(graph)
    order = 1 + max(map(max, dist))
    masks = range(1, 1 << n)
    costs = [[0] * (1 << n) for _ in range(1 << n)]
    for x, y in product(masks, repeat=2):
        costs[x][y] = 2 + max(dist[u][v] for u in vertices(x) for v in vertices(y))
    cuts = []
    for mask in masks:
        side = set(vertices(mask))
        neighbors = set().union(*(set(graph[v]) for v in side)) - side
        cuts.append((mask, len(neighbors)))
    cut_vertex = bool(list(nx.articulation_points(graph)))
    counts["connected exteriors"] += 1
    for a in range(2, 5):
        for contacts in product(masks, repeat=a):
            # Cyclic rotation and reversal preserve all the quantities tested.
            if any(
                t[i:] + t[:i] < contacts
                for t in (contacts, contacts[::-1])
                for i in range(a)
            ):
                continue
            counts["cyclic lists"] += 1
            delta = min(
                graph.degree[v] + sum(bool(z & (1 << v)) for z in contacts)
                for v in graph
            )
            kmax = min(
                size + sum(bool(z & mask) for z in contacts)
                for mask, size in cuts
            )
            if n <= 3:
                require(fan_order(graph, contacts) == kmax, list(graph.edges), contacts)
                counts["flow comparisons"] += 1
            length = feasible_cycle(contacts, costs)
            for k in range(2, min(kmax, order + 1) + 1):
                detail = (list(graph.edges), contacts, k, delta, order, length)
                bound = k * (delta - k + 2)
                require(length >= bound, "circumference", *detail)
                if length + n + k * (k - 1) <= (k + 1) * delta:
                    require(order < k, "Problem 2", *detail)
                    counts["Problem 2 cases"] += 1
                counts["admissible triples"] += 1
                counts[f"k={k}"] += 1
                counts["equalities"] += length == bound
                counts["with cuts"] += cut_vertex
                counts["nontraceable"] += order < n


def clique_at(graph, v, size):
    first = len(graph)
    added = list(range(first, first + size))
    graph.add_edges_from(combinations([v] + added, 2))
    return added


def targeted():
    # A large middle block, two end cliques and a third branch at 2.
    # Two universal contacts and one singleton blocker. The high option at
    # vertex 2 occurs twice. Only the gap between the universals counts it.
    graph = nx.complete_graph(5)
    left = clique_at(graph, 0, 4)
    right = clique_at(graph, 1, 4)
    branch = clique_at(graph, 2, 4)
    dist = distances(graph)
    order = 1 + max(map(max, dist))
    require(order == 13 and dist[left[0]][right[0]] == 12, order)
    full = (1 << len(graph)) - 1
    contacts = (full, full, 1 << 2)
    require(fan_order(graph, contacts) == 3, contacts)
    delta = min(graph.degree[v] + 2 + (v == 2) for v in graph)
    require(delta == 6 and min(graph.degree[v] for v in branch) == 4, delta)
    costs = {full: {full: order + 1, 4: max(dist[2]) + 2},
             4: {full: max(dist[2]) + 2}}
    require(feasible_cycle(contacts, costs) >= 3 * (delta - 1), costs)

    # A terminal run of b=2<M=4 edges and a second branch of order 2
    # at its inner boundary. The two short cliques both receive four
    # contacts, maintaining the same minimum degree.
    graph = nx.complete_graph(5)
    left = clique_at(graph, 0, 2)
    branch = clique_at(graph, 0, 2)
    right = clique_at(graph, 1, 4)
    full = (1 << len(graph)) - 1
    extra = sum(1 << v for v in left + branch)
    contacts = (full, full, extra, extra)
    require(fan_order(graph, contacts) >= 3, contacts)
    dist = distances(graph)
    order = 1 + max(map(max, dist))
    require(order == 11 and dist[left[0]][right[0]] == 10, order)
    delta = min(
        graph.degree[v] + sum(bool(z & (1 << v)) for z in contacts) for v in graph
    )
    require(delta == 6, delta)
    costs = {
        x: {y: 2 + max(dist[u][v] for u in vertices(x) for v in vertices(y))
            for y in set(contacts)}
        for x in set(contacts)
    }
    require(feasible_cycle(contacts, costs) >= 3 * (delta - 1), costs)

    # Negative controls. A marked vertex's full degree alone does not
    # suffice when the labels of its unmarked neighbors are zero.
    graph = nx.complete_bipartite_graph(2, 3)
    graph.add_edge(0, 1)
    require(graph.degree[1] == 4 > distances(graph)[0][2] == 3, "weak marks")
    # Weakening the path threshold by one fails for every k in this range.
    for k in range(3, 25):
        t, b = k + 1, k - 2
        length, delta = t * (b + 1), t + b - 1
        require(length + 1 == k * (delta - k + 2), "threshold", k)


def main():
    counts = Counter()
    for graph in nx.graph_atlas_g():
        if not 1 <= len(graph) <= 5 or not nx.is_connected(graph):
            continue
        require(list(graph) == list(range(len(graph))), list(graph))
        marked(graph, counts)
        check_graph(graph, counts)
    targeted()
    print("Direct local and marked checks:", dict(sorted(counts.items())))
    print("Targeted branch cases and negative controls passed.")


if __name__ == "__main__":
    main()
