"""Independent finite challenges to MAXIMUM.md, with no sampling of counterexamples."""

from itertools import product

import networkx as nx


def trees(first, last):
    for n in range(first, last + 1):
        for tree in nx.nonisomorphic_trees(n):
            p, q = nx.bipartite.sets(tree)
            x = min((p, q), key=lambda side: (len(side), min(tree.degree[u] for u in side)))
            if len(x) >= 2:
                yield tree, x


def embedding(tree, host):
    """Backtrack on actual tree edges, with interchangeable unused vertices collapsed."""
    root = max(tree, key=lambda v: tree.degree[v])
    order = [(None, root), *nx.bfs_edges(tree, root)]
    adj = {v: frozenset(host[v]) for v in host}
    allowed = {u: {v for v in host if host.degree[v] >= tree.degree[u]} for u in tree}
    used, image = set(), {}

    def visit(i):
        if i == len(order):
            return True
        parent, u = order[i]
        choices = allowed[u] - used
        if parent is not None:
            choices &= adj[image[parent]]
        tried = set()
        for v in choices:
            if adj[v] in tried:
                continue
            tried.add(adj[v])
            image[u] = v
            used.add(v)
            if visit(i + 1):
                return True
            used.remove(v)
        return False

    return visit(0)


def augmented(a, b, tau, columns, edges):
    # Z is 0,...,a-2, v is a-1. Each bit denotes a present red edge to that row.
    host = nx.Graph()
    start = a + len(columns)
    host.add_nodes_from(range(start + b - 1))
    for j, col in enumerate(columns):
        host.add_edges_from((a + j, i) for i in range(a) if (col >> i) & 1)
    host.add_edges_from((a + i, a + j) for i, j in edges)
    host.add_edges_from((i, start + j) for i in range(a - 1) for j in range(b - tau))
    host.add_edges_from((a - 1, start + b - tau + j) for j in range(tau - 1))
    return host


def check_cores():
    # All red graphs on at most four core sites, up to simultaneous column permutation.
    # The graph atlas reduces the internal edge sets. Use all row incidences afterwards.
    total = mixed = nonintegral = 0
    graphs = [g for g in nx.graph_atlas_g() if 2 <= len(g) <= 4]
    for tree, x in trees(4, 9):
        a, b = len(x), len(tree) - len(x)
        tau = min(tree.degree[u] for u in x)
        htop = len(tree) - 1 - tau
        v = 1 << (a - 1)
        # A column adjacent to every row would be among the reserved sites.
        weights = [
            (a - 1 - (c & (v - 1)).bit_count()) * htop + (0 if c & v else tau * (a - 1))
            for c in range(2 * v - 1)
        ]
        for g in graphs:
            choices = [[c for c, w in enumerate(weights) if w // (a - 1) <= g.degree[i]] for i in g]
            for cols in product(*choices):
                host = augmented(a, b, tau, cols, g.edges())
                if not embedding(tree, host):
                    raise AssertionError((list(tree.edges), cols, list(g.edges)))
                if (
                    total % 509 == 0
                    and not nx.isomorphism.GraphMatcher(host, tree).subgraph_is_monomorphic()
                ):
                    raise AssertionError("reference embedding disagrees")
                total += 1
                mixed += len({c & v for c in cols}) == 2
                nonintegral += any(weights[c] % (a - 1) for c in cols)
    if not mixed or not nonintegral:
        raise AssertionError("missed mixed or nonintegral cases")
    return total, mixed, nonintegral


def branch_inequalities():
    count = internal = assignments = 0
    for tree, x in trees(4, 14):
        a, n = len(x), len(tree)
        z = a - 1
        tau = min(tree.degree[u] for u in x)
        trimmed = tree.subgraph(x | {v for v in tree if v not in x and tree.degree[v] > 1})
        terminals = [v for v in x if trimmed.degree[v] == 1]
        d = min(tree.degree[v] for v in terminals)
        htop = n - 1 - tau
        count += 1
        internal += d > tau
        for u in terminals:
            if tree.degree[u] != d:
                continue
            y = next(iter(trimmed[u]))
            stripped = tree.copy()
            stripped.remove_node(y)
            sizes = sorted(len(c) for c in nx.connected_components(stripped) if u not in c)
            t = tree.degree[y]
            if d > tau and d * z > htop * (a - t):
                raise AssertionError("missing lower bound on core order")
            for f in range(z + 1):
                if d > tau and f <= a - t:
                    continue
                required = sum(sizes[: max(0, t - 1 - (z - f))]) + d - tau
                if required * z > htop * f:
                    raise AssertionError((list(tree.edges), u, f))
                assignments += 1
    if not internal:
        raise AssertionError("no internal minimizer")
    return count, internal, assignments


def sharpness():
    tested = 0
    for tree, x in trees(4, 9):
        a, b = len(x), len(tree) - len(x)
        tau = min(tree.degree[u] for u in x)
        for c in range(3):
            # Saturate every contact capacity simultaneously.
            host = nx.complete_bipartite_graph(a, b - 1)
            for _ in range(c):
                host = nx.disjoint_union(host, nx.complete_graph(a + b - 1))
            incident = list(range(a, a + tau - 1)) + list(range(a + b - 1, len(host)))
            if embedding(tree, host) or len(incident) != tau - 1 + c * (a + b - 1):
                raise AssertionError("equality template")
            for i in range(a):
                complement = nx.complement(host.subgraph(set(incident) - set(host[i])))
                if max(map(len, nx.find_cliques(complement)), default=0) != c:
                    raise AssertionError("contact capacity")
            tested += 1
    # Equal prices (n−1)/a fail for c=1 under unequal independence bounds.
    # Use a double star with center degrees 2 and 4. E has three red sites,
    # all joined to v. Its only charge goes to the other exterior vertex.
    tree = nx.Graph([(0, 1), (0, 2), (1, 3), (1, 4), (1, 5)])
    host = augmented(2, 4, 1, [2] * 3, nx.complete_graph(3).edges())
    if embedding(tree, host) or 3 * 2 <= len(tree) - 1:
        raise AssertionError("equal-price counterexample")
    return tested


if __name__ == "__main__":
    print("core, mixed, nonintegral", check_cores())
    print("trees, internal minima, load choices", branch_inequalities())
    print("equality templates", sharpness())
