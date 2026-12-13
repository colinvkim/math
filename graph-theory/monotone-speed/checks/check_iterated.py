"""Exact secondary objectives and permutation orbit loss on bounded cases."""

from collections import Counter
from itertools import combinations
from math import factorial, prod

import networkx as nx
from speed import local_expansion


def require(ok, *case):
    if not ok:
        raise ArithmeticError(case)


def partitions(n, minimum=1):
    if not n:
        yield ()
    for i in range(minimum, n + 1):
        for rest in partitions(n - i, i):
            yield (i, *rest)


def permutation_graphs(n, pairs, lengths):
    blocks = []
    image = []
    for length in lengths:
        start = len(image)
        blocks.extend([start] * length)
        image.extend(start + (i + 1) % length for i in range(length))
    edge_index = {edge: i for i, edge in enumerate(pairs)}
    covered = set()
    graphs = [(0, 0)]
    for uv in pairs:
        if uv in covered:
            continue
        edge = uv
        bits = 0
        while edge not in covered:
            covered.add(edge)
            bits |= 1 << edge_index[edge]
            edge = tuple(sorted(image[i] for i in edge))
        u, v = uv
        # The endpoints can swap under a power of this permutation.
        swaps = blocks[u] == blocks[v] and any(
            image_power(image, u, j) == v and image_power(image, v, j) == u for j in range(1, n + 1)
        )
        graphs += [(mask | bits, b + int(not swaps)) for mask, b in graphs]
    return graphs


def image_power(image, v, n):
    for _ in range(n):
        v = image[v]
    return v


def orbit_check(n, expected):
    pairs = list(combinations(range(n), 2))
    subsets = []
    for vertices in range(1, 1 << n):
        mask = sum(
            1 << i for i, (u, v) in enumerate(pairs) if (vertices >> u) & 1 and (vertices >> v) & 1
        )
        subsets.append((mask, vertices.bit_count()))
    total, samples = 0, 0
    for lengths in partitions(n):
        models = permutation_graphs(n, pairs, lengths)
        centralizer = prod(lengths) * prod(factorial(c) for c in Counter(lengths).values())
        total += len(models) * factorial(n) // centralizer
        for graph, b in models:
            # b <= (# vertex cycles) * max induced density iff some subset witnesses this.
            require(
                any(len(lengths) * (graph & mask).bit_count() >= b * v for mask, v in subsets),
                n,
                lengths,
                graph,
                b,
            )
        samples += len(models)
    require(total == factorial(n) * expected, "orbit total", n, total)
    return samples, total


def padded_tests():
    count = 0
    for k, depth in [(1, 4), (2, 3), (3, 3)]:
        tree = nx.path_graph(2)
        for j in range(1, depth + 1):
            for u, degree in list(tree.degree):
                for _ in range(k + 1 - degree):
                    tree.add_edge(u, len(tree))
            s = local_expansion([tree])
            require(not s.attained and s.value == k, k, j, s)
            require(s.corrections == (0,) * (j - 1) + (k,), k, j, s)
            count += 1
    for k in range(1, 7):
        s = local_expansion([nx.star_graph(k)])
        require(s.attained and not any(s.corrections), k, s)
        count += 1
    return count


if __name__ == "__main__":
    atlas = Counter(map(len, nx.graph_atlas_g()))
    tests = [orbit_check(n, atlas[n]) for n in range(1, 7)]
    print("Orbit representatives and permutation-graph pairs", *map(sum, zip(*tests, strict=True)))
    print("Exact secondary objective tests", padded_tests())
