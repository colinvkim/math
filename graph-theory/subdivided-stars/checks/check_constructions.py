"""Finite witnesses for FIRST, GROUPS and THREE. No unbounded claim relies on this file."""

from itertools import combinations, product

import networkx as nx


def require(value, evidence):
    if not value:
        raise AssertionError(evidence)


def matching(left, allowed):
    """Augment from a new left vertex in the residual graph."""
    pairs = {}

    def augment(i, used):
        for j in left[i] & allowed:
            if j not in used:
                used.add(j)
                if j not in pairs or augment(pairs[j], used):
                    pairs[j] = i
                    return True
        return False

    return sum(augment(i, set()) for i in left)


def contains(adj, arms, m):
    """Choose the center and *all* roots, then match to unrestricted unused positions."""
    vertices = set(adj)
    for v, neighborhood in adj.items():
        for roots in combinations(sorted(neighborhood), arms):
            free = vertices.difference(roots, [v])
            if matching({i: adj[i] for i in roots}, free) >= m:
                return True
    return False


def check_reference():
    trees = {}
    for arms in range(1, 7):
        for m in range(1 + min(arms, 6 - arms)):
            tree = nx.star_graph(arms)
            tree.add_edges_from((i, arms + i) for i in range(1, m + 1))
            trees[arms, m] = tree
    comparisons = 0
    atlas = nx.graph_atlas_g()
    require(len(atlas) == 1253, len(atlas))
    for graph in atlas:
        adj = {v: set(graph[v]) for v in graph}
        for (arms, m), tree in trees.items():
            if len(tree) <= len(graph):
                model = nx.isomorphism.GraphMatcher(graph, tree)
                require(
                    contains(adj, arms, m) == model.subgraph_is_monomorphic(), (graph.name, arms, m)
                )
                comparisons += 1
    return comparisons


def direct(blue, arms, m, order):
    require(set(blue) == set(range(order)), order)
    for v, neighbors in blue.items():
        require(v not in neighbors and all(v in blue[w] for w in neighbors), v)
    require(not contains(blue, arms, m), ("blue", arms, m, order))
    red = {v: set(blue).difference(blue[v], [v]) for v in blue}
    require(not contains(red, arms, m), ("red", arms, m, order))


def single(arms, m):
    p = next(p for p in range(2, m) if p * (p - 1) >= arms - 1)
    left = set(range(arms))
    right = set(range(arms, 2 * arms - 1))
    blue = {i: side - {i} for side in (left, right) for i in side}
    for i in range(p):
        blue[i].difference_update(range(p))
        for pos in range(i * (p - 1), (i + 1) * (p - 1)):
            v = arms + pos % (arms - 1)
            blue[i].add(v)
            blue[v].add(i)
    direct(blue, arms, m, 2 * arms - 1)


def connect(links, u, v):
    require(u != v and v not in links[u], (u, v))
    links[u].add(v)
    links[v].add(u)


def groups(M, z, n):
    j = (M + 3 * z - 1) // (2 * z)
    s = j * z
    t = M - s
    p = 2 * s - M - z
    odd = p * s % 2
    links = [set() for _ in range(s)]
    cross = []
    pos = 0
    for h in range(j):
        size = t - (odd if h == 0 else 0)
        for i in range(z):
            u = h * z + i
            for v in range(h * z, u):
                connect(links, u, v)
            for a in range(p // 2):
                connect(links, u, (h + 1) % j * z + (i + a) % z)
            cross.append({k % n for k in range(pos, pos + size)})
        pos += size
    require(pos >= n, (pos, n))
    if p % 2:
        if j % 2 == 0:
            for i in range(s // 2):
                connect(links, i, i + s // 2)
        elif z % 2 == 0:
            for h, i in product(range(j), range(z // 2)):
                connect(links, h * z + z // 2 + i, (h + 2) % j * z + i)
        else:
            for h in [0, j - 1, *range(2, j - 1, 2)]:
                for i in range(z):
                    connect(links, h * z + i, (h + 1) % j * z + (i + p // 2) % z)
    return links, cross


def exceptions(D, merge):
    """Nonuniform triples for M = 2D+4 with D a multiple of three."""
    links = [set() for _ in range(D + 4)]
    cross = [set() for _ in links]
    for h in range(D // 3):
        for i in range(3 * h, 3 * h + 3):
            cross[i].update(range(D * h, D * (h + 1)))
            for j in range(3 * h, i):
                connect(links, i, j)
    offset = D * D // 3
    pos = offset
    if D % 2 == 0:
        for i in range(D, D + 4):
            cross[i].add(pos)
        pos += 1
    for i in range(D, D + 4):
        for j in range(D, i):
            connect(links, i, j)
        for _ in range(D // 3 - 1 + (D % 2 if i == D else 0)):
            for j in range(D, D + 4):
                if j != i:
                    cross[j].add(pos)
            pos += 1
    used = 0
    for i in range(D, D + 4):
        for _ in range(D - len(cross[i])):
            connect(links, i, used)
            used += 1
    require((D - used) % 2 == 0, (D, used))
    for i in range(used, (D + used) // 2):
        connect(links, i, i + (D - used) // 2)
    if merge:
        for i in range(D - 3, D):
            cross[i].remove(offset - 1)
            cross[i].add(0)
        for i in range(D, D + 4):
            cross[i] = {v - 1 for v in cross[i]}
    return links, cross


def verify(M, z, n, links, cross, full):
    """Check the local obstruction on the actual rows, including the four exceptions."""
    s = len(cross)
    rows = set(range(s))
    columns = set(range(n))
    require(len(links) == s <= min(M - z, n + z), (M, z, n, s))
    require(set.union(*cross) == columns, ("support", M, z, n))
    for i in rows:
        require(links[i] <= rows - {i} and all(i in links[j] for j in links[i]), i)
        d = len(cross[i])
        require(s - 1 - len(links[i]) <= d, ("red", i, d))
        residual = {j: cross[j] for j in links[i]}
        mu = matching(residual, columns - cross[i])
        require(2 * d + mu <= M - z, ("blue", M, z, n, i, d, mu))
    for j in columns:
        d = sum(j in row for row in cross)
        # All residual edges on this side meet one of the s-d remaining marked rows.
        require(d >= z and 2 * d + s - d <= M, (M, z, n, j, d))
    # Inactive rows see no column and have residual matching number at most s.
    if full:
        side = set(range(n + z))
        opposite = set(range(n + z, 2 * n + z))
        blue = {i: side - {i} for i in side}
        blue.update({i: opposite - {i} for i in opposite})
        for i in rows:
            blue[i].difference_update(rows)
            blue[i].update(links[i])
            for j in cross[i]:
                blue[i].add(n + z + j)
                blue[n + z + j].add(i)
        direct(blue, n + 1, M - 1, 2 * n + z)


def family():
    seen = set()
    count = 0
    direct_count = 0
    for z in range(2, 10):
        for M in range(8 * z, 12 * z + 3):
            j = (M + 3 * z - 1) // (2 * z)
            p = 2 * j * z - M - z
            seen.add((p % 2, j % 2, z % 2))
            last = j * (M - j * z) - p * j * z % 2
            start = 2 * M - z
            for n in range(start, last + 1):
                full = z == 2 and n == last
                verify(M, z, n, *groups(M, z, n), full)
                count += 1
                direct_count += full
    require(len(seen) == 8, seen)
    for D, merge in product([75, 78, 81, 84], [False, True]):
        n = (D * D + 4 * D) // 3 - 3 - int(merge)
        M = 2 * D + 4
        j = (M + 8) // 6
        require(n == j * (M - 3 * j) + 1 - int(merge), (D, n))
        verify(M, 3, n, *exceptions(D, merge), False)
    return count, direct_count


def thresholds():
    """Test arithmetic at the transition, including small exceptional orders."""
    count = 0
    for m in range(1, 1001):
        M = m + 1
        D = (M - 2) // 2
        j = (M + 5) // 4
        t = M - 2 * j
        require(D - 1 <= t <= D, (M, t, D))
        for n in range(max(2 * m, j * t + 1), D * (M - D) // 2 + 1):
            require(D == t + 1 and D >= 7 and D * (M - D) - 2 * n <= 2, (m, n))
            count += 1
        if M < 150:
            continue
        D = (M - 3) // 2
        j = (M + 8) // 6
        t = M - 3 * j
        p = M - 3 - 2 * t
        n0 = j * t
        cutoff = n0 + (1 if M % 6 == 4 else -(3 * j * p % 2))
        for n in range(cutoff + 1, D * (M - D) // 3 + 1):
            for degree in range(t, D + 1):
                gap = degree * (M - degree) - 3 * n
                require(
                    gap < 0
                    or (gap == 0 and degree == t and (M - degree) * p % 2 == 1)
                    or (gap <= 7 and (M - degree) % 3 != 0),
                    (M, n, degree, gap),
                )
                count += 1
    return count


def main():
    print("Root tests against graph monomorphism", check_reference())
    cases = [(L, m) for m in range(5, 11) for L in range(2 * m + 2, (m - 1) * (m - 2) + 1, 2)]
    for L, m in cases:
        single(L, m)
    print("First threshold, direct", len(cases))
    print("Full groups and direct subset", family(), "plus eight exceptional colorings")
    print("Arithmetic exclusions", thresholds())


if __name__ == "__main__":
    main()
