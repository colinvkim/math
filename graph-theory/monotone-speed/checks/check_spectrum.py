"""Exact graph models and adversarial credit comparisons. No random inputs."""

from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, gcd

import networkx as nx

stats = Counter()


def check(ok, *witness):
    if not ok:
        raise ArithmeticError(witness)


def add(graph, neighbors):
    u = len(graph)
    if u >= 50000:
        raise OverflowError("model guard")
    graph.add_node(u)
    for v in neighbors:
        check(u != v and v in graph and not graph.has_edge(u, v), u, v)
        graph.add_edge(u, v)
    return u


def copies(graph, count):
    check(count * len(graph) <= 50000, len(graph), count)
    out = nx.Graph()
    out.add_nodes_from(range(count * len(graph)))
    for i in range(count):
        shift = i * len(graph)
        out.add_edges_from((u + shift, v + shift) for u, v in graph.edges)
    return out


def complete_degrees(graph, paths, target):
    order = len(graph)
    count = 2 * (target // 2 + 1)
    out = copies(graph, count)
    high = {u for path in paths for u in path}
    for v in set(graph) - high:
        missing = target - graph.degree(v)
        check(0 <= missing < count, v, missing)
        for i in range(count):
            for delta in range(1, 1 + missing // 2):
                out.add_edge(v + i * order, v + ((i + delta) % count) * order)
            if missing % 2 and i < count // 2:
                out.add_edge(v + i * order, v + (i + count // 2) * order)
    all_paths = [[v + i * order for v in path] for path in paths for i in range(count)]
    return out, all_paths


def single_layer(p, low, rho):
    m = p // rho
    scale = m * (m + 1)
    tau = scale * rho - p * m
    q = tau.denominator
    q *= ceil(max(F(2), 2 * m / tau) / q)
    check(0 < tau <= p and m + 1 <= low and q >= 2, p, m, q)
    last = int(q * tau) - 2 * m
    amounts = [max(0, min(last, (j * tau - m + F(1, 2)) // 1)) for j in range(q + 1)]
    graph = copies(nx.path_graph(q), scale)
    paths = [list(range(i * q, (i + 1) * q)) for i in range(scale)]
    for i in range(q):
        slots = p + int(i == 0 or i == q - 1)
        cheap = amounts[i + 1] - amounts[i]
        check(0 <= cheap <= p, amounts)
        for j in range(slots):
            group = m if j < cheap else m + 1
            for start in range(0, scale, group):
                add(graph, (path[i] for path in paths[start : start + group]))
    return complete_degrees(graph, paths, low)


def many_layers(p, low, rho):
    tau = rho - p
    q = max(2, tau.denominator)
    amounts = [int(j * tau) for j in range(q + 1)]
    amounts[q] -= 1
    graph = nx.path_graph(q)
    path = list(graph)
    add(graph, [0, q - 1])
    for i in range(q):
        available = deque([i] * p)
        for _ in range(p + amounts[i + 1] - amounts[i]):
            v = add(graph, [available.popleft()])
            available.extend([v] * (low - 1))
    return complete_degrees(graph, [path], low)


def inspect_model(graph, paths, low, rho):
    """Reconstruct all distances and shortest-path counts from the graph alone."""
    high = {v for path in paths for v in path}
    dist = nx.multi_source_dijkstra_path_length(graph, high, weight=None)
    check(len(dist) == len(graph), "disconnected")
    cap = 0
    for _ in range(max(dist.values()) - 1):
        cap = 1 + (low - 1) * cap
    p = graph.degree(paths[0][0]) - 2
    check(p * cap < rho, "radius", max(dist.values()), p, low, rho)
    levels = sorted(graph, key=dist.get)
    k = {}
    for v in levels:
        k[v] = 1 if not dist[v] else sum(k[w] for w in graph[v] if dist[w] < dist[v])
    credits = {}
    for v in reversed(levels):
        children = sum(credits[w] for w in graph[v] if dist[w] > dist[v])
        credits[v] = children + (0 if v in high else F(1, k[v]))
    for path in paths:
        check(sum(credits[v] for v in path) == rho * len(path), path, rho)
        for a, b in combinations(range(len(path) + 1), 2):
            total = sum(credits[v] for v in path[a:b])
            for u in ([path[a - 1]] if a else []) + path[b : b + 1]:
                total += F(1, len(set(graph[u]) & high))
            check(total >= rho * (b - a), total, path, a, b, rho)
            stats["intervals"] += 1
    return high


def model(mu, marked=False):
    """mu is the target average degree. Marked outputs omit the single common hub."""
    if mu.denominator == 1:
        d = int(mu) - int(marked)
        if marked:
            return nx.complete_graph(d), set(range(d))
        return nx.complete_graph(d + 1), set()
    high_degree = ceil(mu) - 2 * int(marked)
    low = high_degree + (1 if marked else -1)
    p = high_degree - 2
    rho = 1 / (mu % 1) - 1
    if rho <= F(p, low):
        stats["recursive"] += 1
        base, _ = model(high_degree - low * rho)
        graph = copies(base, low)
        high = set(graph)
        for u in base:
            for _ in range(high_degree - base.degree(u)):
                add(graph, [u + i * len(base) for i in range(low)])
        check(set(graph) - high, "empty complement")
    else:
        if rho <= p:
            stats["single"] += 1
            graph, paths = single_layer(p, low, rho)
        else:
            stats["multiple"] += 1
            graph, paths = many_layers(p, low, rho)
        high = inspect_model(graph, paths, low, rho)
    check(
        all(d == (high_degree if v in high else low) for v, d in graph.degree),
        "degrees",
        mu,
    )
    total = 2 * (graph.number_of_edges() + marked * len(high))
    check(total == mu * len(graph), "target", mu, total, len(graph))
    return graph, high


def exits(graph, marked, low, radius):
    """Literal nonbacktracking recursion with shortest paths by direct BFS."""
    weights = [0]
    for _ in range(radius):
        weights.append(1 + (low - 1) * weights[-1])

    def cost(u, v, depth):
        if v in marked:
            return F(1, len(set(graph[v]) & marked)) if depth == 1 else 0
        distances = nx.single_source_shortest_path_length(graph, v, cutoff=depth)
        nearest = min(distances[t] for t in marked if t in distances)
        if depth != nearest:
            return 0
        ways = sum(
            1
            for t in marked
            if distances.get(t) == depth
            for _ in nx.all_shortest_paths(graph, v, t)
        )
        total = F(1 + (low - graph.degree(v)) * weights[radius - depth], ways)
        if depth < radius:
            total += sum(cost(v, w, depth + 1) for w in graph[v] if w != u)
        return total

    return {(u, v): cost(u, v, 1) for u in marked for v in graph[u]}


def compare(graph, old_marks, low, radius, removals):
    after = exits(graph, old_marks, low, radius)
    for smaller, new_marks, stable in removals:
        before = exits(smaller, new_marks, low, radius)
        for edge, mass in before.items():
            if edge[0] in stable:
                check(mass >= after[edge], list(graph.edges), old_marks, edge, mass, after[edge])
                stats["comparisons"] += 1


def removals(graph, full, marks=None):
    for edge in graph.edges:
        reduced = graph.copy()
        reduced.remove_edge(*edge)
        new = marks if marks is not None else full - set(edge)
        yield reduced, new, full - set(edge)
    if marks is not None:
        for u in marks:
            yield graph, marks - {u}, full - {u}


def monotonicity():
    for graph in nx.graph_atlas_g():
        if not 2 <= len(graph) <= 6:
            continue
        d = max(dict(graph.degree).values())
        if d not in (3, 4):
            continue
        full = {v for v in graph if graph.degree(v) == d}
        for radius in (1, 2, 3):
            compare(graph, full, d - 1, radius, removals(graph, full))
        if len(graph) <= 5:
            eligible = sorted(v for v in graph if graph.degree(v) < 4)
            for choices in product((False, True), repeat=len(eligible)):
                marks = {u for u, use in zip(eligible, choices, strict=True) if use}
                full = {u for u in marks if graph.degree(u) == 3}
                if full:
                    compare(graph, marks, 4, 2, removals(graph, full, marks))


def run():
    for marked in (False, True):
        for q in range(2, 8):
            start, stop = (4, 7) if marked else (2, 7)
            for p in range(start * q, stop * q):
                if gcd(p, q) == 1:
                    graph, _ = model(F(p, q), marked)
                    stats["marked" if marked else "ordinary"] += 1
                    stats["vertices"] += len(graph)
    monotonicity()
    print("Spectrum", dict(sorted(stats.items())))


if __name__ == "__main__":
    run()
