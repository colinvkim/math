"""Test LISTS and EQUALITY by direct injections, without using their peeling algorithm."""

from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product

import networkx as nx


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def rows(graph):
    return tuple(sum(1 << v for v in graph[u]) for u in range(len(graph)))


def independence(graph):
    # Exhaust all induced subsets of a graph on at most seven positions.
    adj = rows(graph)
    values = [0]
    for m in range(1, 1 << len(graph)):
        i = next(bits(m))
        c = m ^ (1 << i)
        values.append(max(values[c], 1 + values[c & ~adj[i]]))
    return values


def assignments(tree, host, allowed):
    # A direct list-embedding test, ordering by static domains.
    order = sorted(tree, key=lambda v: (allowed[v].bit_count(), -tree.degree[v]))
    placed = {}

    def search(i, used):
        if i == len(order):
            return True
        vertex = order[i]
        choices = allowed[vertex] & ~used
        for neighbor in tree[vertex]:
            if neighbor in placed:
                choices &= host[placed[neighbor]]
        for j in bits(choices):
            if host[j].bit_count() < tree.degree[vertex]:
                continue
            placed[vertex] = j
            if search(i + 1, used | (1 << j)):
                return True
            del placed[vertex]
        return False

    return search(0, 0)


def host_graph(adj, misses, q=0):
    s, a = len(adj), len(misses)
    shared = ((1 << q) - 1) << (s + a)
    host = list(adj) + [0] * (a + q)
    for i, c in enumerate(misses):
        host[s + i] = ((1 << s) - 1) ^ c
        if i:
            host[s + i] |= shared
        for j in bits(host[s + i]):
            host[j] |= 1 << (s + i)
    return tuple(host)


def check_weighted():
    data = []
    for tree in nx.graph_atlas_g():
        if not 2 <= len(tree) <= 5 or not nx.is_forest(tree):
            continue
        for a in (1, 2, 3):
            for x in combinations(tree, a):
                if a == len(tree) or any((u in x) == (v in x) for u, v in tree.edges()):
                    continue
                if not tree.size() or min(tree.degree[i] for i in x) < 1:
                    continue
                # Relabel rows in all distinguishable ways, also allowing disconnected forests.
                seen = set()
                for order in permutations(x):
                    signature = tuple(tuple(sorted(tree[i])) for i in order)
                    if signature in seen:
                        continue
                    seen.add(signature)
                    data.append((tree, order, len(tree) - a, nx.is_tree(tree)))
    count = spare = forests = 0
    for graph in nx.graph_atlas_g():
        s = len(graph)
        if not 1 <= s <= 4:
            continue
        alpha = independence(graph)
        adj = rows(graph)
        for tree, x, b, connected in data:
            qmax = b - tree.degree[x[0]] if connected else 0
            if b - qmax > s:
                continue
            domains = [
                [c for c in range(1 << s) if alpha[c] * tree.degree[u] <= s - b + qmax] for u in x
            ]
            for misses in product(*domains):
                cost = b + sum(tree.degree[i] * alpha[c] for i, c in zip(x, misses, strict=True))
                for q in range(max(0, cost - s), qmax + 1):
                    host = host_graph(adj, misses, q)
                    supply = (1 << s) - 1 | ((1 << q) - 1) << (s + len(x))
                    allowed = {v: supply for v in tree}
                    for j, u in enumerate(x):
                        allowed[u] = (1 << (s + j)) | misses[j]
                    if not assignments(tree, host, allowed):
                        raise AssertionError((list(tree.edges), x, misses, adj, q))
                    count += 1
                    spare += q > 0
                    forests += not connected
    if not min(spare, forests):
        raise AssertionError("degenerate test range")
    return count, spare, forests


@cache
def partitions(total, size):
    # Unordered partitions of labelled positions into equal parts.
    def build(ground):
        if not ground:
            yield ()
            return
        for rest in combinations(ground[1:], size - 1):
            group = (ground[0], *rest)
            for tail in build(tuple(x for x in ground if x not in group)):
                yield (group, *tail)

    return tuple(build(tuple(range(total))))


@cache
def predicted(a, b, k):
    # Construct exactly the allowed cross colors and site graphs from all block partitions.
    n = a + b
    s = k * (n - 1) - a
    universe = (1 << s) - 1
    options = set()
    for parts in partitions(s + a, n - 1):
        adj = [0] * s
        missed = [0] * a
        free = []
        for group in parts:
            sites = [i for i in group if i < s]
            mask = sum(1 << i for i in sites)
            for i in group:
                if i >= s:
                    missed[i - s] = universe ^ mask
            if len(group) - len(sites) == a:
                free.extend(combinations(sites, 2))
            else:
                for u in sites:
                    adj[u] = mask ^ (1 << u)
        for pattern in range(1 << len(free)):
            variant = adj.copy()
            for j in bits(pattern):
                u, v = free[j]
                variant[u] |= 1 << v
                variant[v] |= 1 << u
            options.add((tuple(variant), tuple(sorted(missed))))
    return options


def check_equality():
    atlas = nx.graph_atlas_g()
    evaluations = critical = shapes = 0
    for n, k in [(3, 2), (3, 3), (4, 2), (4, 3), (5, 2), (6, 2)]:
        for tree in nx.nonisomorphic_trees(n):
            parts = nx.bipartite.sets(tree)
            for x, y in (parts, parts[::-1]):
                a, b = len(x), len(y)
                s = (n - 1) * k - a
                if a > b or s > 7:
                    continue
                shapes += 1
                options = predicted(a, b, k)
                allowed = {v: (1 << (s + a if v in x else s)) - 1 for v in tree}
                found = 0
                for graph in atlas:
                    if len(graph) != s:
                        continue
                    if nx.isomorphism.GraphMatcher(graph, tree).subgraph_is_monomorphic():
                        continue
                    adj, alpha = rows(graph), independence(graph)
                    candidates = [c for c, h in enumerate(alpha) if h < k]
                    for misses in combinations_with_replacement(candidates, a):
                        host = host_graph(adj, misses)
                        observed = not assignments(tree, host, allowed)
                        if observed != ((adj, misses) in options):
                            raise AssertionError((list(tree.edges), x, adj, misses, observed))
                        evaluations += 1
                        found += observed
                if not found:
                    raise AssertionError(("missing extremal", n, a, b, k))
                critical += found
    return shapes, evaluations, critical


if __name__ == "__main__":
    print("injections, shared supply, forests", check_weighted())
    print("orientations, templates, critical", check_equality())
