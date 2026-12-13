"""Search for extra automorphisms of the constructions and for small obstructions."""

from collections import Counter
from itertools import combinations, islice, permutations, product
from math import gcd

import networkx as nx


def construction(d, t):
    """Produce the finite witnesses from CYCLIC.md without coloring their vertices."""
    if d == 4:
        pattern = ("AC0", "AB0", "AB1", "CB0", "CB2")
    elif t == 3:
        pattern = ("AB0", "BC0", "CA1", "AL0")
    elif t in (5, 7):
        pattern = ("AB0", "AD0", "DC0", "AE0", "BC0", "BC1")
    else:
        pattern = ("AB0", "BC0", "CA0", "AP0", "BP1", "CP3")
    graph = nx.Graph()
    for i in range(t):
        for a, b, shift in pattern:
            graph.add_edge((a, i), (b, (i + int(shift)) % t))
        if d == 3 and t == 3:
            graph.add_edge(("F", 0), ("B", i))
    return graph


def check_constructions():
    count = 0
    for d, orders in [(3, (3, 5, 7, 9, 11, 13, 15, 25, 27)), (4, (5, 7, 11, 13, 25))]:
        for t in orders:
            n = 3 * t if d == 4 else {3: 13, 5: 25, 7: 35}.get(t, 4 * t)
            graph = construction(d, t)
            if (
                len(graph) != n
                or not nx.is_connected(graph)
                or max(dict(graph.degree).values()) != d
            ):
                raise ValueError("order, connectivity or degree failed", d, t)
            if d == 3 and t >= 9 and not nx.is_regular(graph):
                raise ValueError("expected cubic", t)
            matcher = nx.isomorphism.GraphMatcher(graph, graph)
            actual = {
                tuple(mapping[v] for v in graph)
                for mapping in islice(matcher.isomorphisms_iter(), t + 1)
            }
            expected = {
                tuple((a, (i + shift) % t) if a != "F" else ("F", 0) for a, i in graph)
                for shift in range(t)
            }
            if actual != expected:
                raise ValueError("translation test", d, t, len(actual))
            count += 1
    print("Full groups of connected witnesses verified:", count)


def local_options(t, budget, allow_short):
    """Choose all internal edges and counts of attached short orbits."""
    for k in range(budget // 2 + 1):
        for internal in combinations(range(1, (t + 1) // 2), k):
            for short in range(1 + (budget - 2 * k if allow_short else 0)):
                yield internal, short


def profiles(t, d, quotient, tree, allow_short):
    """Every nonempty shift set on a tree edge may be translated to contain zero."""
    size = len(quotient)
    more = [e for e in quotient.edges if e not in tree and e[::-1] not in tree]
    edges = tree + more
    degree = [d] * size
    shifts = {}

    def visit(index):
        if index == len(edges):
            options = [tuple(local_options(t, b, allow_short)) for b in degree]
            for local in product(*options):
                yield dict(shifts), local
            return
        a, b = edges[index]
        base = (0,) if index < len(tree) else ()
        for k in range(1, min(degree[a], degree[b]) + 1):
            degree[a] -= k
            degree[b] -= k
            for extra in combinations(range(len(base), t), k - len(base)):
                values = base + extra
                shifts[a, b] = values
                shifts[b, a] = tuple(-x % t for x in values)
                yield from visit(index + 1)
            degree[a] += k
            degree[b] += k

    yield from visit(0)


def lifted_edges(t, shifts, local):
    """Edges of a concrete graph, including every attached short orbit."""
    edges = []
    for (a, b), subset in shifts.items():
        if a < b:
            for x, h in product(range(t), subset):
                edges.append(((a, x, 0), (b, (x + h) % t, 0)))
    for a, (internal, short) in enumerate(local):
        for x, h in product(range(t), internal):
            edges.append(((a, x, 0), (a, (x + h) % t, 0)))
        for x, j in product(range(t), range(1, short + 1)):
            edges.append(((a, x, 0), (a, x % (t // 3), j)))
    return edges


def extra_symmetry(t, tree, shifts, local):
    """Find a nontranslation by raw edge tests, without using centered sets or faces."""
    size = len(local)
    identity = tuple(range(size))
    edges = lifted_edges(t, shifts, local)
    directed = set(edges) | {(y, x) for x, y in edges}
    for perm in permutations(identity):
        if any(local[i][1] != local[j][1] for i, j in enumerate(perm)):
            continue
        if any((perm[i], perm[j]) not in shifts for i, j in shifts):
            continue
        # On a tree edge the source zero-labelled vertices are adjacent.
        # Try every possible image difference at their destination orbits.
        for differences in product(*(shifts[perm[i], perm[j]] for i, j in tree)):
            offsets = [0] * size
            for (i, j), delta in zip(tree, differences, strict=True):
                offsets[j] = offsets[i] + delta
            for unit in range(t - 1, 0, -1):
                if gcd(unit, t) != 1 or (perm == identity and unit == 1):
                    continue
                image = {
                    (i, x, j): (perm[i], (unit * x + offsets[i]) % (t if j == 0 else t // 3), j)
                    for i, (_, short) in enumerate(local)
                    for j in range(1 + short)
                    for x in range(t if j == 0 else t // 3)
                }
                if all((image[x], image[y]) in directed for x, y in edges):
                    if set(image.values()) != set(image):
                        raise ValueError("invalid lift", t, tree, shifts, local)
                    return True
    return False


def check_small_quotients():
    counts = Counter()
    for quotient in nx.graph_atlas_g():
        k = len(quotient)
        if not (1 <= k <= 4) or not nx.is_connected(quotient):
            continue
        tree = list(nx.bfs_edges(quotient, 0))
        for d, orders in [(3, (3, 5, 7, 9)), (4, (5, 7, 11))]:
            for t in orders:
                if (d == 4 and k >= 3) or (k == 4 and t == 9):
                    continue
                allow_short = d == 3 and t % 3 == 0 and k < 4
                for shifts, local in profiles(t, d, quotient, tree, allow_short):
                    if not extra_symmetry(t, tree, shifts, local):
                        raise ValueError("no extra symmetry", t, d, shifts, local)
                    counts[d, k] += 1
    expected = {(3, 1): 25, (3, 2): 190, (3, 3): 1136, (3, 4): 1920, (4, 1): 27, (4, 2): 763}
    if counts != expected:
        raise ValueError("quotient coverage", counts)
    print("Nontranslation witnesses by (degree cap, full orbits):", dict(counts))


if __name__ == "__main__":
    check_constructions()
    check_small_quotients()
