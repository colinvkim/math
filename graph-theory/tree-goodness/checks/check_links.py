"""Exhaust small link obstructions and the separated construction in LINKS.md."""

from itertools import combinations, permutations

import networkx as nx


def embeds(needle, host):
    if len(needle) > len(host) or needle.size() > host.size():
        return False
    return nx.isomorphism.GraphMatcher(host, needle).subgraph_is_monomorphic()


def direct(needle, host):
    edges = list(nx.convert_node_labels_to_integers(needle).edges())
    return any(all(g[v] in host[g[u]] for u, v in edges) for g in permutations(host, len(needle)))


def witness_extension(tree, a, tau, witness):
    # The red witness is isolated. All missing pairs have the last center v as one end.
    graph = nx.complete_graph(a)
    v = a - 1
    spare = range(a, a + len(tree) + tau)
    graph.add_nodes_from(spare)
    graph.add_edges_from((u, r) for u in range(v) for r in spare)
    graph.add_edges_from((v, a + i) for i in range(tau - 1))
    if embeds(tree, graph) or embeds(tree, witness):
        raise AssertionError(("red obstruction", tree.edges(), witness.edges(), a, tau))


def check_links():
    atlas = nx.graph_atlas_g()
    cases = sharp = unique = without_independent = 0
    for n in range(2, 8):
        for tree in nx.nonisomorphic_trees(n):
            parts = nx.bipartite.sets(tree)
            a = min(map(len, parts))
            tau = min(tree.degree[x] for side in parts if len(side) == a for x in side)
            matching = nx.max_weight_matching(tree, maxcardinality=True)
            if tau < 2 and len(matching) < a:
                continue
            unique += tau >= 2
            free = [g for g in atlas if not embeds(tree, g)]
            for k in range(1, 5):
                cap = (n - 1) * (k - 1)
                if cap > 7:
                    continue
                candidate = [g for g in free if len(g) <= cap]
                for link in (h for h in atlas if len(h) == k):
                    # Simulates a unique minimum-degree vertex. All other links
                    # have order above cap. Check against a permutation search.
                    witness = next(
                        red for red in reversed(candidate) if not embeds(link, nx.complement(red))
                    )
                    p = len(witness)
                    if not k - 1 <= p <= cap:
                        raise AssertionError(("range", k, p, cap))
                    all_fit = all(direct(link, nx.complement(g)) for g in free if len(g) == k)
                    if (p == k - 1) != all_fit:
                        raise AssertionError(("link test", tree.edges(), link.edges(), p))
                    if k < n and all_fit != (link.size() == 0):
                        raise AssertionError(("independence", tree.edges(), link.edges(), k))
                    if link.size() == k * (k - 1) // 2 and p != cap:
                        raise AssertionError(("clique", tree.edges(), k, p))
                    witness_extension(tree, a, tau, witness)
                    cases += 1
                    sharp += p == cap
                    without_independent += all_fit and link.size() > 0
    if not 0 < sharp < cases or not unique or not without_independent:
        raise AssertionError("missing boundary cases")
    return cases, sharp, without_independent


def check_stars():
    # For all red graphs on seven vertices, test every proper center
    # neighborhood, including singleton links and links with isolated vertices.
    atlas = nx.graph_atlas_g()
    tested = 0
    for b in range(1, 4):
        for k in range(1, 4):
            links = [graph for graph in atlas if len(graph) == k]
            for link in links:
                max_contacts = -1
                for red in atlas:
                    if len(red) != 7 or max(dict(red.degree).values()) >= b:
                        continue
                    for size in range(max_contacts + 1, 8):
                        for choices in combinations(red, size):
                            if not direct(link, nx.complement(red.subgraph(choices))):
                                max_contacts = size
                                break
                        else:
                            break
                # Independent whole-graph reference with no restriction to subsets.
                cap = b * (k - 1)
                p = max(
                    len(g)
                    for g in atlas
                    if len(g) <= cap
                    and max(dict(g.degree).values(), default=0) < b
                    and not embeds(link, nx.complement(g))
                )
                if p != max_contacts:
                    raise AssertionError(
                        ("star link capacity", b, list(link.edges), max_contacts, p)
                    )
                tested += 1
    return tested


if __name__ == "__main__":
    print("link tests, saturated, strict nonempty links with p=k-1", check_links())
    print("star contact tests", check_stars())
