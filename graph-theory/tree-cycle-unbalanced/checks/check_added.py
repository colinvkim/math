"""Take all old critical colorings, then optimize an apex with missing edges.

The enumeration of old colorings uses no structural classification. Blue path
and cycle tests determine which singleton or pair of blue neighbors forces a
target. The red search considers all subsets, including the empty subset.
"""

from itertools import combinations

import networkx as nx
from check_small import complement, contains_tree, new_cycle, require, rows, survivors
from classification import parts


def add_apex(edges, mask):
    n = len(edges)
    return (*[row | (((mask >> i) & 1) << n) for i, row in enumerate(edges)], mask)


def has_path(blue, m):
    """Reach[mask] records possible final vertices of a simple path on mask."""
    if len(blue) < m:
        return False
    reach = [0] * (1 << len(blue))
    for i in range(len(blue)):
        reach[1 << i] = 1 << i
    for mask, ends in enumerate(reach):
        if ends and mask.bit_count() == m:
            return True
        choices = 0
        while ends:
            bit = ends & -ends
            choices |= blue[bit.bit_length() - 1]
            ends ^= bit
        choices &= ~mask
        while choices:
            bit = choices & -choices
            reach[mask | bit] |= bit
            choices ^= bit
    return False


def best_blue(blue, m, cycle):
    n = len(blue)
    bad = [0] * n
    test = new_cycle if cycle else has_path
    if not cycle:
        for i in range(n):
            if test(add_apex(blue, 1 << i), m):
                bad[i] |= 1 << i
    for i, j in combinations(range(n), 2):
        if bad[i] >> i & 1 or bad[j] >> j & 1:
            continue
        if test(add_apex(blue, (1 << i) | (1 << j)), m):
            bad[i] |= 1 << j
            bad[j] |= 1 << i
    # Include or omit the least element to maximize the safe blue subset.
    score = [0] * (1 << n)
    for mask in range(1, len(score)):
        bit = mask & -mask
        i = bit.bit_length() - 1
        score[mask] = score[mask ^ bit]
        if not bad[i] & bit:
            score[mask] = max(score[mask], 1 + score[(mask ^ bit) & ~bad[i]])
    return score


def exact(tree, m):
    best_cycle = best_path = -1
    pool = survivors(tree, m)
    path_count = 0
    for red in pool:
        blue = complement(red)
        path = not has_path(blue, m)
        path_count += int(path)
        cycle_score = best_blue(blue, m, True)
        path_score = best_blue(blue, m, False) if path else None
        full = (1 << len(red)) - 1
        unsafe = bytearray(full + 1)
        for mask in range(full + 1):
            if not unsafe[mask]:
                unsafe[mask] = contains_tree(add_apex(red, mask), tree)
            unused = full ^ mask
            if unsafe[mask]:
                # Propagate rejection to every immediate superset.
                while unused:
                    bit = unused & -unused
                    unsafe[mask | bit] = 1
                    unused ^= bit
                continue
            best_cycle = max(best_cycle, mask.bit_count() + cycle_score[unused])
            if path:
                best_path = max(best_path, mask.bit_count() + path_score[unused])
    return (best_cycle + 1, best_path + 1), (len(pool), path_count)


def main():
    comparisons = 0
    for g in nx.graph_atlas_g():
        if 3 <= len(g) <= 6:
            for m in range(3, len(g) + 1):
                direct = nx.isomorphism.GraphMatcher(g, nx.path_graph(m))
                require(has_path(rows(g), m) == direct.subgraph_is_monomorphic(), g, m)
                comparisons += 1
    print(comparisons, "path decisions compared with NetworkX")
    fork = nx.Graph([(0, 1), (1, 2), (2, 3), (3, 4), (3, 5)])
    short = nx.Graph([(0, 1), (1, 2), (1, 3), (3, 4)])
    for tree, degree in (
        (nx.star_graph(2), 1),
        (nx.star_graph(3), 2),
        (nx.path_graph(5), 1),
        (short, 0),
        (fork, 1),
        (nx.path_graph(7), 1),
    ):
        x, y = parts(tree)
        a, b = len(x), len(y)
        for m in (a + 2 * b, a + 2 * b + 1):
            target = (
                a + b if m == a + 2 * b and m % 2 else a + 1 + degree,
                a + min(tree.degree[u] for u in x) - 1,
            )
            got, counts = exact(tree, m)
            print("T", tuple(tree.edges), "m", m, "bases", counts, "thresholds", got, flush=True)
            require(got == target, tree.edges, m, got, target)


if __name__ == "__main__":
    main()
