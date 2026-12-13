"""Brute-force checks of the cover family in COVER.md."""

from itertools import combinations, permutations

import networkx as nx


def alpha(graph):
    return max(map(len, nx.find_cliques(nx.complement(graph))), default=0)


def contains(graph, needle):
    if len(needle) > len(graph) or graph.size() < needle.size():
        return False
    return nx.isomorphism.GraphMatcher(graph, needle).subgraph_is_monomorphic()


def misses_covers(tree, graph):
    # Equivalent direct test: use the graph as a core with unbounded independent padding.
    # Enumerate the padded vertices by finding independent preimages.
    for size in range(1, len(graph) + 1):
        for subset in combinations(tree, size):
            if tree.subgraph(set(tree) - set(subset)).size():
                continue
            edges = list(tree.subgraph(subset).edges())
            for images in permutations(graph, size):
                f = dict(zip(subset, images, strict=True))
                if all(f[i] in graph[f[j]] for i, j in edges):
                    return False
    return True


def exceptions(graph, k):
    covered = set()
    for clique in nx.find_cliques(nx.complement(graph)):
        if len(clique) >= k + 1:
            covered.update(clique)
    return graph.subgraph(set(graph) - covered)


def small_hosts():
    atlas = nx.graph_atlas_g()
    triples = instances = 0
    for n in range(2, 8):
        for tree in nx.nonisomorphic_trees(n):
            a = min(map(len, nx.bipartite.sets(tree)))
            for k in range(1, 7):
                candidates = [
                    g for g in atlas if len(g) < a and alpha(g) <= k and misses_covers(tree, g)
                ]
                for order in range(k * (n - 1) + 1, 8):
                    triples += 1
                    found = set()
                    for graph in atlas:
                        if len(graph) != order or contains(graph, tree):
                            continue
                        instances += 1
                        actual = exceptions(graph, k)
                        for i, candidate in enumerate(candidates):
                            if nx.is_isomorphic(actual, candidate):
                                found.add(i)
                                break
                        else:
                            raise AssertionError(("extra", k, list(tree.edges), list(graph.edges)))
                    if len(found) != len(candidates):
                        raise AssertionError(("missing", k, order, list(tree.edges)))
    return triples, instances


def bounds():
    atlas = nx.graph_atlas_g()
    cases = tests = equal = 0
    for n in range(2, 12):
        for tree in nx.nonisomorphic_trees(n):
            a = min(map(len, nx.bipartite.sets(tree)))
            nu = len(nx.max_weight_matching(tree, maxcardinality=True))
            allowed = [(len(g), alpha(g)) for g in atlas if len(g) < a and misses_covers(tree, g)]
            for k in range(1, 6):
                actual = max(order for order, independence in allowed if independence <= k)
                if actual > min(a - 1, k * (nu - 1)):
                    raise AssertionError(("bound", tree.edges(), k, actual))
                if (k == 1 and actual != nu - 1) or (k >= a - 1 and actual != a - 1):
                    raise AssertionError(("endpoint", tree.edges(), k, actual))
                cases += 1
                if min(nu, k) < 2:
                    continue
                threshold = (k - 1) * (nu - 1) + 1
                adequate = all(
                    sum(tree.degree[v] == 1 for v in tree[w]) >= threshold
                    for w in tree
                    if tree.degree[w] > 1
                )
                if adequate != (actual == k * (nu - 1)):
                    raise AssertionError(("leaf criterion", tree.edges(), k, actual))
                tests += 1
                equal += adequate
    if not equal:
        raise AssertionError("test failed to exercise sharpness")
    return cases, tests, equal


if __name__ == "__main__":
    print("triples, red tree-free hosts", small_hosts())
    print("tree-parameter pairs, leaf tests, matching equalities", bounds())
