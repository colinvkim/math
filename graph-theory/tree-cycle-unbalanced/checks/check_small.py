"""Exhaust all colorings up to isomorphism in small cases by minimum-degree extension.

No structural theorem enters the pruning or the subgraph tests.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations

import networkx as nx
from classification import classify, parts


def require(test, *details):
    if not test:
        raise ValueError(details)


def rows(graph):
    return tuple(sum(1 << w for w in graph[v]) for v in range(len(graph)))


def graph(red):
    g = nx.empty_graph(len(red))
    g.add_edges_from((i, j) for i, j in combinations(g, 2) if red[i] >> j & 1)
    return g


def complement(red):
    full = (1 << len(red)) - 1
    return tuple(full ^ (1 << i) ^ row for i, row in enumerate(red))


def contains_tree(red, tree):
    """Backtrack along a rooted tree, using only actual host edges."""
    if len(red) < len(tree):
        return False
    root = max(tree, key=tree.degree)
    pattern = [(i, j, tree.degree[j]) for i, j in nx.bfs_edges(tree, root)]
    # Resolve all nonleaves first. Every parent still precedes its children.
    pattern.sort(key=lambda item: item[2] == 1)
    degrees = list(map(int.bit_count, red))
    twins = defaultdict(int)
    for i, neighbors in enumerate(red):
        twins[neighbors] |= 1 << i
    image = {}

    def extend(k, used):
        if k == len(pattern):
            return True
        parent, child, need = pattern[k]
        pool = red[image[parent]] & ~used
        while pool:
            bit = pool & -pool
            v = bit.bit_length() - 1
            if degrees[v] >= need and (red[v] & ~used).bit_count() >= need - 1:
                image[child] = v
                if extend(k + 1, used | bit):
                    return True
            # Unused vertices with identical open neighborhoods are interchangeable.
            pool &= ~twins[red[v]]
        return False

    for v, degree in enumerate(degrees):
        if degree >= tree.degree[root]:
            image[root] = v
            if extend(0, 1 << v):
                return True
    return False


def new_cycle(blue, length):
    """Only cycles through the last vertex can be new."""
    if len(blue) < length or blue[-1].bit_count() < 2:
        return False

    @cache
    def visit(last, used):
        if used.bit_count() == length:
            return bool(blue[-1] & (1 << last))
        pool = blue[last] & ~used
        while pool:
            bit = pool & -pool
            if visit(bit.bit_length() - 1, used | bit):
                return True
            pool ^= bit
        return False

    root = len(blue) - 1
    answer = visit(root, 1 << root)
    visit.cache_clear()
    return answer


def extensions(red):
    """Reinsert one minimum-degree vertex in all possible ways.

    Its degree q is at most the old minimum plus one. Vertices of
    old degree q - 1 necessarily belong to its neighborhood.
    """
    n = len(red)
    degrees = list(map(int.bit_count, red))
    for q in range(min(degrees) + 2):
        forced = [i for i, d in enumerate(degrees) if d < q]
        if len(forced) > q:
            continue
        free = [i for i, d in enumerate(degrees) if d >= q]
        for extra in combinations(free, q - len(forced)):
            mask = sum(1 << i for i in (*forced, *extra))
            yield (*[d | ((mask >> i & 1) << n) for i, d in enumerate(red)], mask)


def representatives(pool, tree, m):
    by_key = defaultdict(list)
    for base in pool:
        for red in extensions(base):
            if contains_tree(red, tree) or new_cycle(complement(red), m):
                continue
            degrees = list(map(int.bit_count, red))
            key = tuple(
                sorted(
                    (degrees[i], sum(degrees[j] for j in range(len(red)) if row >> j & 1))
                    for i, row in enumerate(red)
                )
            )
            g = graph(red)
            if not any(nx.is_isomorphic(g, other) for other in by_key[key]):
                by_key[key].append(g)
                yield red


def survivors(tree, m):
    a = len(parts(tree)[0])
    pool = [(0,)]
    for _ in range(1, m + a - 2):
        pool = list(representatives(pool, tree, m))
    return pool


def kind(red, tree, m):
    blue = graph(complement(red))
    flag = classify(tree, blue, m)
    require(flag, "unclassified survivor", m, tuple(tree.edges), red)
    if flag == "split":
        return "split"
    small = len(parts(tree)[0])
    inside = [i for i in blue if blue.degree[i] >= small]
    inner_edges = graph(red).subgraph(inside).number_of_edges()
    return str(inner_edges)


def reference():
    """Check both search routines against NetworkX on the Atlas through six vertices."""
    count = 0
    for g in nx.graph_atlas_g():
        if not 3 <= len(g) <= 6:
            continue
        for n in range(3, len(g) + 1):
            for t in nx.nonisomorphic_trees(n):
                direct = nx.isomorphism.GraphMatcher(g, t).subgraph_is_monomorphic()
                require(direct == contains_tree(rows(g), t), "tree search", rows(g), n)
                count += 1
            want = nx.isomorphism.GraphMatcher(g, nx.cycle_graph(n)).subgraph_is_monomorphic()
            r = rows(g)
            found = any(
                new_cycle(tuple(v & ((1 << k) - 1) for v in r[:k]), n) for k in range(n, len(g) + 1)
            )
            require(found == want, "cycle search", r, n)
            count += 1
    print(count, "comparisons with NetworkX")


def main():
    reference()
    for n, m, expected in (
        (5, 8, {"0": 2, "1": 3}),
        (5, 9, {"0": 2, "1": 3}),
        (6, 10, {"0": 2, "1": 3, "2": 3, "3": 3, "4": 3}),
        (7, 11, {"0": 7, "1": 13, "split": 1}),
        (7, 12, {"0": 7, "1": 13}),
    ):
        tree = nx.path_graph(n)
        if n == 6:
            tree.remove_edge(4, 5)
            tree.add_edge(3, 5)
        pool = survivors(tree, m)
        counts = Counter(kind(red, tree, m) for red in pool)
        print("Tree", tuple(tree.edges), "m", m, "forms", len(pool), dict(counts), flush=True)
        require(counts == expected, n, m, counts, expected)


if __name__ == "__main__":
    main()
