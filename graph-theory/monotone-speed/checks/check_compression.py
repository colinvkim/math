"""Try to break the local-embedding and data-recovery assertions of compression."""

from collections import Counter
from functools import lru_cache
from itertools import permutations

import networkx as nx


def require(ok, *witness):
    if not ok:
        raise ArithmeticError(witness)


def quasi(out):
    """Independent set reaching all vertices by at most two forward arcs."""
    remaining = set(out)
    order = []
    while remaining:
        u = min(remaining)
        order.append(u)
        remaining.remove(u)
        remaining.difference_update(out[u])
    result = set()
    for u in reversed(order):
        if not any(u in out[v] for v in result):
            result.add(u)
    return result


def expand(vertices, out):
    return vertices | {w for v in vertices for w in out[v]}


def check_quasi():
    arcs = list(permutations(range(4), 2))
    for mask in range(1 << len(arcs)):
        out = {i: set() for i in range(4)}
        for j, (u, v) in enumerate(arcs):
            if mask >> j & 1:
                out[u].add(v)
        chosen = quasi(out)
        require(all(not (out[u] & chosen) for u in chosen), out, chosen)
        require(expand(expand(chosen, out), out) == set(out), out, chosen)
    print("Loopless digraphs on four vertices", 1 << len(arcs))


@lru_cache(maxsize=10)
def trees(t):
    return tuple(tree for order in range(2, t + 1) for tree in nx.nonisomorphic_trees(order))


@lru_cache(maxsize=10)
def planted(t):
    seeds = []
    for tree in trees(t):
        for u, d in tree.degree:
            if d != 1:
                continue
            rooted = nx.bfs_tree(tree, u)
            if not any(nx.is_isomorphic(rooted, s) for s in seeds):
                seeds.append(rooted)
    return tuple(seeds)


def first_embedding(planted_tree, graph, root, excluded):
    # Greedily choose a maximal family. All vertices of a single image must be distinct.
    edges = list(planted_tree.edges)
    images = {edges[0][0]: root}

    def step(i):
        if i == len(edges):
            return set(images.values()) - {root}
        parent, child = edges[i]
        for v in graph[images[parent]]:
            if v in excluded or v in images.values():
                continue
            images[child] = v
            result = step(i + 1)
            if result is not None:
                return result
            del images[child]
        return None

    return step(0)


def locally_maps(tree, graph, root=None):
    """Literal distance-one and distance-two disequalities, with an optional pin."""
    start = next(iter(tree))
    plain = tree.to_undirected() if tree.is_directed() else tree
    edges = list(nx.bfs_edges(plain, start))
    conflict = {x: set(nx.single_source_shortest_path_length(plain, x, 2)) for x in plain}
    images = {}

    def step(i):
        if i == len(edges):
            return True
        parent, child = edges[i]
        unavailable = {images[x] for x in conflict[child] if x in images}
        for v in graph[images[parent]]:
            if v in unavailable:
                continue
            images[child] = v
            if step(i + 1):
                return True
            del images[child]
        return False

    for vertex in graph if root is None else [root]:
        images[start] = vertex
        if step(0):
            return True
    return False


def ball(graph, x, radius):
    return set(nx.single_source_shortest_path_length(graph, x, radius))


def compress(graph, t, cap, stats):
    # Varying cap stresses the mathematical reduction independently of the asymptotics.
    high = {u for u, d in graph.degree if d > cap}
    low = set(graph) - high
    path = nx.Graph()
    path.add_nodes_from(sorted(low))
    high_edges, skipped, contacts = set(), set(), set()
    for u, v in sorted(graph.edges):
        if u in high and v in high:
            high_edges.add((u, v))
        elif u in high or v in high:
            contacts.add((u, v) if u in high else (v, u))
        elif v in ball(path, u, 2 * t):
            skipped.add((u, v))
        else:
            path.add_edge(u, v)

    initial = path.copy()
    initial.add_nodes_from(sorted(high))
    initial.add_edges_from(sorted(contacts))
    q = {t: t + 1}
    for s in range(t - 1, 1, -1):
        q[s] = (t + 1) * (q[s + 1] + 1)
    blockers = {u: set() for u in high}
    hit = []
    for u in sorted(high):
        for branch in planted(t):
            forbidden = set()
            for _ in range(q[len(branch)]):
                occupied = first_embedding(branch, initial, u, forbidden)
                if occupied is None:
                    blockers[u].update(forbidden)
                    hit.append((u, branch))
                    break
                forbidden.update(occupied)
            else:
                stats["robust branches"] += 1
    near = {x: ball(path, x, 2 * t) for x in low}
    restricted = {(u, x) for u, x in contacts if near[x] & blockers[u]}
    rest = contacts - restricted

    def adjacent(u, x):
        return {(v, y) for v in (blockers[u] & high) | {u} for y in near[x] if (u, x) != (v, y)}

    out = {edge: adjacent(*edge) & rest for edge in rest}
    kept = quasi(out)
    require(all(not (out[e] & kept) for e in kept), "adjacent contacts", out, kept)
    result = path.copy()
    result.add_nodes_from(sorted(high))
    result.add_edges_from(sorted(kept))

    # Use only retained data to regenerate the candidate pairs, in both orientations.
    candidates = set(high_edges)
    candidates.update((x, y) for x in low for y in near[x] if x != y)
    candidates.update((u, x) for u in high for b in blockers[u] & low for x in near[b])
    possible = set(kept)
    for _ in range(2):
        possible |= {edge for pair in possible for edge in adjacent(*pair)}
    candidates.update(possible)
    for u, v in graph.edges:
        require(
            result.has_edge(u, v) or (u, v) in candidates or (v, u) in candidates,
            "missing pair",
            u,
            v,
        )
    for u, branch in hit:
        require(
            not locally_maps(branch, result, u),
            "planted tree meets a hitting set",
            list(graph.edges),
            list(result.edges),
            u,
            list(branch.edges),
        )
    stats.update(
        {
            "graphs": 1,
            "removed low edges": len(skipped),
            "hitting sets": len(hit),
            "blocked contacts": len(restricted),
            "arc deletions": len(rest - kept),
            "kept contacts": len(kept),
        }
    )
    return result


def check_case(graph, t, cap, stats):
    kept = compress(graph, t, cap, stats)
    reference = graph
    if len(graph) > 1000:
        # A positive certificate in this small induced subgraph suffices.
        # Naive VF2 symmetry branching among thousands of leaves is slow.
        subset = {0, 1, 2, 3}
        for u in [0, 1]:
            subset.update(sorted(graph[u])[:6])
        reference = graph.subgraph(subset)
    for tree in trees(t):
        stats["tree comparisons"] += 1
        if not locally_maps(tree, kept):
            continue
        # Independent ordinary embedding check via VF2 subgraph monomorphism.
        require(
            nx.isomorphism.GraphMatcher(reference, tree).subgraph_is_monomorphic(),
            list(graph.edges),
            list(kept.edges),
            list(tree.edges),
        )
    return kept


def two_hubs():
    # At t=5, q_2,q_3,q_4,q_5 are 1554,258,42,6. Two common
    # contacts make a C4. Supply enough paths and forks that the
    # compression is allowed to retain it despite P5 folding over C4.
    graph = nx.complete_bipartite_graph(2, 2)
    for u in [0, 1]:
        for length, count in [(1, 1554), (2, 258), (3, 42), (4, 6)]:
            for _ in range(count):
                nx.add_path(graph, [u, *range(len(graph), len(graph) + length)])
        for _ in range(6):
            a = len(graph)
            graph.add_edges_from([(u, a), (a, a + 1), (a + 1, a + 2), (a + 1, a + 3)])
    return graph


def main():
    check_quasi()
    stats = Counter()
    for graph in nx.graph_atlas_g():
        if 1 <= len(graph) <= 6:
            for cap in (1, 2, 3, 6):
                check_case(graph, 5, cap, stats)
    for hubs in (2, 3, 4):
        graph = nx.complete_bipartite_graph(hubs, 175)
        check_case(graph, 4, hubs, stats)
        # Imbalanced hub neighborhoods and low paths test truncation and directed reachability.
        graph.add_edges_from((v, v + 1) for v in range(hubs, hubs + 172, 3))
        for v in range(hubs, hubs + 170, 4):
            graph.remove_edge(0, v)
        check_case(graph, 4, hubs + 1, stats)
    example = two_hubs()
    kept = check_case(example, 5, 3, stats)
    require(kept.subgraph(range(4)).number_of_edges() == 4, "missing retained C4")
    print("Two-hub graph with retained C4", len(example))
    for name in ("arc deletions", "kept contacts", "robust branches", "removed low edges"):
        require(stats[name] > 0, "untested branch", name)
    print("Compression", dict(stats))


if __name__ == "__main__":
    main()
