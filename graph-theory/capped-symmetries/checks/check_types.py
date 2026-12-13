"""Finite tests of the support criterion, placement factors and V4 example."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import factorial, prod

import networkx as nx


def edge(a, b):
    return (min(a, b), max(a, b))


def group(vertices, edges, marks=()):
    """Brute-force automorphisms, fixing each marked subset setwise."""
    for images in permutations(vertices):
        f = dict(zip(vertices, images, strict=True))
        if any({f[x] for x in mark} != mark for mark in marks):
            continue
        if all(edge(f[a], f[b]) in edges for a, b in edges):
            yield f


def support(maps):
    return {x for f in maps for x in f if f[x] != x}


def exterior(graph, selected):
    exterior_sets = {}
    for x in graph:
        if x not in selected and (r := selected.intersection(graph[x])):
            exterior_sets[x] = r
    return exterior_sets


def rank(d, selected, ports):
    return (d - 2) * len(selected) + sum(len(mark) - 2 for mark in ports.values())


def canonical(selected, ports, edges):
    """Permute the two label sets independently. Count all encodings of the minimum."""
    best = None
    copies = 0
    for a, b in product(permutations(selected), permutations(ports)):
        order = a + b
        bits = tuple(edge(x, y) in edges for x, y in combinations(order, 2) if x in selected)
        if best is None or bits < best:
            best = bits
            copies = 0
        copies += bits == best
    return (len(selected), len(ports), best), copies


@cache
def residual_count(q, regular):
    """Number of labelled completions by direct subset enumeration, including edges on ports."""
    n = len(q)
    pairs = tuple(combinations(range(n), 2))
    total = 0
    for bits in range(1 << len(pairs)):
        degree = [0] * n
        for i, (a, b) in enumerate(pairs):
            if bits >> i & 1:
                degree[a] += 1
                degree[b] += 1
        if all((x == y if regular else x <= y) for x, y in zip(degree, q, strict=True)):
            total += 1
    return total


def check_atlas():
    """Read actual groups in the graph atlas. Test every proposed moved set."""
    atlas = Counter()
    placements = Counter()
    predicted = {}
    counts = Counter()
    for graph in nx.graph_atlas_g():
        n = len(graph)
        if not 1 <= n <= 6:
            continue
        edges = {edge(a, b) for a, b in graph.edges}
        maps = list(group(tuple(graph), edges))
        moved = support(maps)
        actual = exterior(graph, moved)
        if any(len(r) < 2 for r in actual.values()):
            raise ValueError("singleton external contact", graph.name, actual)
        weight = factorial(n) // len(maps)
        degrees = [graph.degree[x] for x in graph]
        for d, regular in product((3, 4), (False, True)):
            if max(degrees) > d or (regular and min(degrees) < d):
                continue
            case = (d, regular, n)
            atlas[case] += weight
            counts["graphs"] += 1
            for mask in range(1 << n):
                selected = {x for x in graph if mask >> x & 1}
                ports = exterior(graph, selected)
                if any(len(r) < 2 for r in ports.values()):
                    continue
                vertices = selected | {x for x, r in ports.items() if len(r) == d}
                marks = [r for r in ports.values() if len(r) < d]
                internal = {e for e in edges if set(e) <= vertices}
                local = list(group(tuple(vertices), internal, marks))
                if support(local) != selected:
                    if selected == moved:
                        raise ValueError("actual support rejected", graph.name, case)
                    continue
                counts["placements"] += 1
                if not selected <= moved:
                    raise ValueError("support forcing failed", graph.name, selected)
                if selected == moved:
                    if len(local) != len(maps):
                        raise ValueError("wrong exact group size", graph.name)
                else:
                    counts["enlargements"] += 1
                    diff = rank(d, moved, actual) - rank(d, selected, ports)
                    bound = (d - 2) * len(moved - selected)
                    bound -= sum(len(r) - 2 for x, r in ports.items() if x in moved)
                    if diff < bound or bound <= 0 or (regular and diff % 2):
                        raise ValueError("rank test failed", graph.name, selected, diff, bound)
                key, copies = canonical(selected, ports, edges)
                placements[case, key] += weight
                fixed = n - len(selected) - len(ports)
                q = tuple(sorted([d] * fixed + [d - len(r) for r in ports.values()]))
                num = factorial(n) * residual_count(q, regular)
                den = factorial(fixed) * copies
                if num % den:
                    raise ValueError("nonintegral placement formula", case, key)
                predicted[case, key] = num // den
    for (d, regular, n), total in atlas.items():
        if total != residual_count((d,) * n, regular):
            raise ValueError("atlas coverage failed", d, regular, n)
    expected = {"graphs": 282, "placements": 1678, "enlargements": 1396}
    if predicted != dict(placements) or len(predicted) != 372 or counts != expected:
        raise ValueError("placement counts disagree", counts)
    print("Atlas through order six:", dict(counts), "type tests:", len(predicted))


POINTS = tuple(range(4))
PAIRS = tuple(combinations(POINTS, 2))


def pair_counts(residual, index=0):
    """All multisets of size-two contacts with the specified incidence degrees."""
    if index == len(PAIRS):
        if not any(residual):
            yield ()
        return
    a, b = PAIRS[index]
    for k in range(min(residual[a], residual[b]) + 1):
        rest = residual.copy()
        rest[a] -= k
        rest[b] -= k
        for tail in pair_counts(rest, index + 1):
            yield (k, *tail)


def contains_klein(maps):
    involutions = [
        f for f in maps if any(f[x] != x for x in POINTS) and all(f[f[x]] == x for x in POINTS)
    ]
    return any(all(f[g[x]] == g[f[x]] for x in POINTS) for f, g in combinations(involutions, 2))


def check_klein():
    """Label the support. Do not use the pair-orbit classification."""
    for d in range(3, 8):
        weights = Counter()
        profiles = 0
        for bits in range(1 << len(PAIRS)):
            edges = {e for i, e in enumerate(PAIRS) if bits >> i & 1}
            residual = [d - sum(x in e for e in edges) for x in POINTS]
            for counts in pair_counts(residual):
                marks = [set(e) for e, k in zip(PAIRS, counts, strict=True) if k]
                maps = list(group(POINTS, edges, marks))
                if support(maps) != set(POINTS) or not contains_klein(maps):
                    continue
                profiles += 1
                weights[len(maps)] += Fraction(
                    factorial(d - 1) ** 4 * (d - 1) ** sum(counts),
                    factorial(4) * prod(map(factorial, counts)),
                )
        if d == 3:
            if profiles != 22 or weights != {4: Fraction(344, 9), 24: Fraction(2, 3)}:
                raise ValueError("cubic V4 profile", profiles, weights)
            labelled = weights[4] / sum(weights.values())
            classes = 4 * weights[4] / sum(g * w for g, w in weights.items())
            if labelled != Fraction(172, 175) or classes != Fraction(86, 95):
                raise ValueError("cubic V4 ratios", labelled, classes)
            print("Cubic V4 ratios:", labelled, classes)
        elif profiles != 24 or set(weights) != {4}:
            raise ValueError("V4 profile", d, profiles, weights)
    print("V4 profiles verified at degrees 3 through 7.")


if __name__ == "__main__":
    check_atlas()
    check_klein()
