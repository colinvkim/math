"""Compare the path-forest criterion with actual simple cycles, independently of the proof."""

from collections import Counter
from functools import cache
from itertools import combinations
from random import Random

import networkx as nx
from deletion import degree
from ears import coverage, exterior, layers, profile


def require(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def longest(blue):
    """Cycle DFS over vertices 0,...,N-1. Skip interchangeable unused true twins."""
    n = len(blue)
    rows = [sum(1 << j for j in blue[i]) for i in range(n)]
    group = {}
    for i, adj in enumerate(rows):
        key = adj | (1 << i)
        group[key] = group.get(key, 0) | 1 << i
    twins = [group[adj | 1 << i] for i, adj in enumerate(rows)]

    @cache
    def walk(first, last, used):
        length = used.bit_count()
        best = length if length >= 3 and rows[last] >> first & 1 else 0
        choices = rows[last] & ~used
        while choices:
            bit = choices & -choices
            v = bit.bit_length() - 1
            best = max(best, walk(first, v, used | bit))
            if best == n:
                return n
            choices &= ~twins[v]
        return best

    # It suffices to start at one representative of each true twin class.
    starts = [(g & -g).bit_length() - 1 for g in group.values()]
    answer = max(walk(c, c, 1 << c) for c in starts)
    walk.cache_clear()
    return answer


def brute_ext(blue, low):
    """Try every subset, taking the union at the maximum."""
    best = -1
    chosen = set()
    for k in range(len(low) + 1):
        for subset in combinations(low, k):
            score = 2 * k - len({v for u in subset for v in blue[u] if v not in low})
            if score > best:
                best, chosen = score, set(subset)
            elif score == best:
                chosen.update(subset)
    return chosen


def clique_cases():
    counts = Counter()
    # Every pattern on three low vertices and a three-vertex clique.
    low = set(range(3))
    edges = [(i, j) for i in low for j in range(i + 1, 6)]
    for bits in range(1 << len(edges)):
        blue = nx.empty_graph(6)
        blue.add_edges_from(combinations(range(3, 6), 2))
        blue.add_edges_from(e for i, e in enumerate(edges) if bits >> i & 1)
        z = exterior(blue, low)
        require(z == brute_ext(blue, low), "maximizer", bits)
        predicted = 6 - len(z) + coverage(blue, z)
        # Also compare to using all low vertices, before the private matching.
        require(predicted == 3 + coverage(blue, low), "reduction", bits)
        # If a cycle alternates, it need not have an edge off the low set.
        # The brute test therefore uses a fourth clique vertex.
        blue.add_edges_from((6, v) for v in range(3, 6))
        require(longest(blue) == predicted + 1, "clique criterion", bits, predicted)
        counts[len(z)] += 1
    return dict(counts)


def collars():
    low = {0, 1}
    blue = nx.empty_graph(6)
    blue.add_edges_from([(0, 2), (0, 3), (1, 3), (1, 4)])
    require(coverage(blue, low) == 2, "shared end should concatenate")
    blue.remove_edge(1, 4)
    blue.add_edge(1, 2)
    require(coverage(blue, low) == 1, "shared pair makes a cycle")
    blue = nx.path_graph(6)
    require(coverage(blue, {1, 2, 3, 4}) == 4, "single long run")


def large_cases():
    counts = Counter()
    rng = Random(1909)
    for a in (3, 4, 5):
        n = 2 * a + 1
        tree = nx.path_graph(n)
        for h in range(a + 1):
            gap = a - 2 - h
            m = (7 * n + 1) // 2 + max(0, -gap)
            N = m + gap
            for trial in range(16):
                # Every red edge meets the first a-1 vertices. Thus a red P_n
                # would have a vertex cover smaller than its matching number a.
                blue = nx.empty_graph(N)
                blue.add_edges_from(combinations(range(a - 1, N), 2))
                for i in range(a - 1):
                    for j in range(i + 1, a + 4):
                        if rng.randrange(7) < trial % 7:
                            blue.add_edge(i, j)
                if trial in (6, 8, 10, 13):
                    blue.add_edges_from((0, j) for j in range(a + 4, N, 2))
                got = profile(blue, n, m)
                require(got.exterior == brute_ext(blue, got.low), "exterior", a, h, trial)
                cyc = longest(blue)
                require((cyc < m) == (got.defect > gap), "length", a, h, trial, cyc, got)
                counts["cycle" if cyc >= m else "avoid"] += 1
                if gap < 0:
                    counts["vacuous"] += 1
                elif got.exterior != got.low:
                    counts["private matching"] += 1
                if cyc < m:
                    cap = degree(tree, h)
                    first, mid, last = layers(blue, got, n, cap)
                    require(first <= mid <= last and len(first) < 2 * n, "roles")
                    if cap is not None:
                        red = nx.complement(blue.subgraph(set(blue) - last))
                        require(all(d <= cap for _, d in red.degree), "degree")
                        counts["finite"] += 1
    return dict(counts)


if __name__ == "__main__":
    collars()
    print("All 4096 clique extensions by canonical exterior size", clique_cases())
    print("Original degrees and direct circumference", large_cases())
