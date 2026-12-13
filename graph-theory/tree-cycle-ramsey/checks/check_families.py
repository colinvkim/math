"""Large structured tests for the proof steps absent from the small Atlas.

A block with r anchors in a core clique has r-1 alternating satellites on
the displayed cycle, plus exterior satellites. Each satellite has precisely
the block's anchors as neighbors in the core. A simple cycle using r such
satellites consumes both cycle incidences of every anchor. It then stays
entirely in that block and has length 2r. Hence the displayed cycle is
longest when its length is at least 2r for all blocks. In the final variant
a clique hangs from one satellite at a cut vertex, so no cycle crosses it.
"""

from collections import Counter
from itertools import combinations

import networkx as nx
from check_atlas import cyclic_edges, inspect_cycle, require


def family(k, blocks, tail=0):
    """Each (r, z) describes a block with r anchors and z extra satellites."""
    blue = nx.complete_graph(k)
    first = 0
    c = []
    for r, z in blocks:
        require(1 <= r and first + r <= k and z >= 1, "bad block")
        anchors = list(range(first, first + r))
        first += r
        for i in range(r - 1 + z):
            node = len(blue)
            blue.add_edges_from((node, a) for a in anchors)
            if i < r - 1:
                c.extend((anchors[i], node))
        c.append(anchors[-1])
    c.extend(range(first, k))
    if tail:
        require(len(blocks) == 1 and blocks[0][1] == 1, "attach at unique outside satellite")
        blue.add_edges_from(combinations(range(len(blue) - 1, len(blue) + tail), 2))
    c = tuple(c)
    require(len(set(c)) == len(c) and all(blue.has_edge(*e) for e in cyclic_edges(c)), "cycle")
    require(len(c) >= max(tail + 1, *(2 * r for r, _ in blocks)), "maximality")
    require(len(c) == k + sum(r - 1 for r, _ in blocks), "length")
    require(4 * blue.number_of_edges() >= len(blue) * (len(blue) + 1), "density")
    return blue, c


def test_choices(blue, c, counts):
    outside = set(blue) - set(c)
    n = (len(blue) + 1) // 2
    red = nx.complement(blue)
    require(len(c) >= n + 1 and len(c) > len(outside), "order")
    bad = {x for x in outside if red.degree(x) < n - 1}
    require(2 * len(bad) <= len(outside), "many bad vertices", bad)
    counts["bad_vertices"] += len(bad)
    for a in range(1, min(len(outside), n // 2) + 1):
        valid = 0
        for chosen in combinations(outside, a):
            possible = all(len(set(red[x]) - set(chosen)) >= n - a for x in chosen)
            if len(outside) <= 2 * a or not bad.intersection(chosen):
                require(possible, "choice", chosen)
            valid += int(possible)
            counts["tested_choices"] += 1
            counts["excluded_choices"] += int(not possible)
        require(valid, "no usable choice", a)


def main():
    counts = Counter()
    for k, blocks, tail in [
        (24, [(4, 7)], 0),
        (36, [(2, 2), (3, 2), (3, 2)], 0),
        (20, [(1, 1)] * 6, 0),
        (16, [(14, 1)], 3),
    ]:
        blue, c = family(k, blocks, tail)
        inspect_cycle(blue, c, True, counts)
        test_choices(blue, c, counts)
        z = set(blue) - set(c)
        counts["directed_pairs"] += sum(
            len(z.intersection(blue[u])) * len(z.intersection(blue[v])) for u, v in cyclic_edges(c)
        )
    # Negative control. Density and the numeric hypotheses alone do not
    # imply the common-neighbor conclusion. In K8 a 6-cycle is not longest.
    g = nx.complete_graph(8)
    q = len(set(range(6)).difference(g[6], g[7]))
    require(q + 1 < 2, "negative control")
    require(counts["excluded_choices"] > 0 and counts["directed_pairs"] > 0, "vacuous")
    print("Structured cycles", dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
