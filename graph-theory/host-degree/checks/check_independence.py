"""Test sharp denominators and all unordered graph partitions through order seven."""

from itertools import combinations, product

import networkx as nx

if not __debug__:
    raise RuntimeError("run this check without -O")


def partitions(n):
    if not n:
        yield ()
        return
    v = 1 << (n - 1)
    for blocks in partitions(n - 1):
        yield (*blocks, v)
        for i, block in enumerate(blocks):
            yield (*blocks[:i], block | v, *blocks[i + 1 :])


def independence(masks):
    # Exact dynamic program on subsets, retaining the option to skip a vertex.
    dp = [0]
    for curr in range(1, 1 << len(masks)):
        bit = curr & -curr
        v = bit.bit_length() - 1
        dp.append(max(dp[curr ^ bit], 1 + dp[curr & ~masks[v] & ~bit]))
    return dp[-1]


def sharp(h, k, q):
    assert k * h < q <= (k + 1) * h
    m = q - 1
    level = q // (k + 1)
    external = m - level
    loss = h - level
    assert 2 * level + 1 >= h + 1
    if k == 1:
        assert 2 * external <= m
    elif loss > 0:
        assert m >= 5 * loss - 1
        if loss > 1:
            assert m >= 5 * loss
    bound = m - int(m > k * h and q % (k + 1) == 0)
    # A clique of size v fits exactly when the fewest legal blocks of
    # capacity h can each hold >=v-external vertices.
    parts = (bound + h - 1) // h
    assert bound - bound // parts <= external
    for v in range(bound + 1, m + 2):
        assert v - v // ((v + h - 1) // h) > external
    return external, bound


def tables():
    tests = improvements = 0
    table = {}
    for h, k in product(range(1, 81), range(1, 45)):
        for q in range(k * h + 1, (k + 1) * h + 1):
            ext, bound = sharp(h, k, q)
            tests += 1
            improvements += int(bound < q - 1)
            if h <= 7 and q <= 9:
                for e in range(ext + 1):
                    table[h, e] = min(table.get((h, e), q), bound)
    assert improvements
    return table, tests, improvements


def exhaust(table):
    count = applicable = 0
    for g in nx.graph_atlas_g():
        n = len(g)
        if n < 2:
            continue
        adj = [sum(1 << v for v in g[u]) for u in range(n)]
        degrees = [v.bit_count() for v in adj]
        clique = max(map(len, nx.find_cliques(g)))
        assert independence(adj) == max(map(len, nx.find_cliques(nx.complement(g))))
        # Evaluate every partition of the actual graph, including blocks
        # whose vertices already have arbitrary edges between them.
        all_blocks = list(partitions(n))
        assert len(all_blocks) == (1, 1, 2, 5, 15, 52, 203, 877)[n]
        for blocks in all_blocks:
            h = max(map(int.bit_count, blocks))
            masks = [0] * n
            ext = 0
            for b in blocks:
                pending = b
                while pending:
                    v = pending & -pending
                    i = v.bit_length() - 1
                    masks[i] = (adj[i] | b) ^ v
                    ext = max(ext, degrees[i] - (adj[i] & b).bit_count())
                    pending ^= v
            count += 1
            if (h, ext) not in table:
                continue
            bound = table[h, ext]
            assert clique <= bound
            if bound >= n:
                continue
            applicable += 1
            assert bound * independence(masks) >= n
    assert applicable
    return count, applicable


def blowups():
    # Cyclic joins of five cliques are tight in the real inequality.
    # Also check integer rounding and nonuniform near-extremizers.
    cases = sharp_cases = 0
    for groups in product(range(1, 9), repeat=5):
        n = sum(groups)
        alpha = 2
        clique = max(groups[i] + groups[i - 1] for i in range(5))
        degree = max(groups[i] + groups[i - 1] + groups[i - 2] for i in range(5))
        bound = next(m for m in range(clique, degree + 1) if m >= 5 * (degree - m) - 1)
        assert n <= alpha * bound
        sharp_cases += int(alpha * bound == n)
        if n <= 12:
            graph = nx.Graph()
            owners = [i for i, size in enumerate(groups) for _ in range(size)]
            graph.add_edges_from(
                (u, v)
                for u, v in combinations(range(n), 2)
                if (owners[u] - owners[v]) % 5 in {0, 1, 4}
            )
            assert max(map(len, nx.find_cliques(nx.complement(graph)))) == alpha
            assert max(map(len, nx.find_cliques(graph))) == clique
            assert max(dict(graph.degree).values()) + 1 == degree
        cases += 1
    assert sharp_cases
    return cases, sharp_cases


if __name__ == "__main__":
    values, total, improved = tables()
    print("parameter triples, one-unit improvements", total, improved)
    print("graph partitions, nontrivial checks", exhaust(values))
    print("five-cycle blowups, sharp", blowups())
