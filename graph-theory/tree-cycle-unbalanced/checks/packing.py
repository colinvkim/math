"""Sharp universal packing number in the critical block, and a realizing coloring."""

import networkx as nx


def test(a, b, k, h):
    """The larger-star row for positive proposed h."""
    if not (1 <= a < b <= k * a and h >= 1):
        raise ValueError("Expected 1 <= a < b <= ka and positive h")
    q, r = divmod(b - 1, a)
    c = (a - 1) // (k * h)
    j = max(0, c + 1 - h)
    return c >= 1 and q * j + max(0, j - a + r) >= c


def bound(a, b, m, k):
    """Maximum over all unbalanced trees with fixed parts. The split is excluded."""
    if not (1 <= a < b and k >= 1 and m >= a + 2 * b):
        raise ValueError("Expected 1 <= a < b, k >= 1 and m >= a+2b")
    if b >= (k + 1) * a:
        return (m - 1) // (k + 1)
    if b > k * a:
        return (b - a + k - 1) // k
    lo, hi = 0, 1 + (a - 1) // k
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if test(a, b, k, mid):
            lo = mid
        else:
            hi = mid
    return lo


def realized(a, b, m, k):
    """Tree, interior red graph, blue exterior, blue cross map."""
    h = bound(a, b, m, k)
    tree = nx.star_graph(a)
    for i in range(b - 1):
        tree.add_edge(i % a + 1, len(tree))
    red = nx.empty_graph(m - 1)
    for center in range(0, h * (k + 1), k + 1):
        red.add_edges_from((center, center + j) for j in range(1, k + 1))
    blue = nx.complete_graph(range(1 - a, 0))
    contacts = {}
    if h and b < (k + 1) * a:
        if b > k * a:
            contacts = {u: 0 for u in blue}
        else:
            leaves = [v for v in range(h * (k + 1)) if v % (k + 1)]
            contacts = {u: leaves[i % len(leaves)] for i, u in enumerate(blue)}
            blue = nx.Graph(
                nx.subgraph_view(blue, filter_edge=lambda u, v: contacts[u] == contacts[v])
            )
    return tree, red, blue, contacts

def leading(leaves):
    """Free degree, twice the leading power, and all winning types of universal-center trees.

    The regular type has a number of distinct contacts given in the second coordinate.
    The other two types specify the number of full unmarked trees.
    """
    a = len(leaves)
    z = a - 1
    if a < 2 or min(leaves) < 2:
        raise ValueError("Expected at least two private counts, each at least two")
    t = min(leaves)
    excess = sorted(i - t for i in leaves)
    total = sum(excess)
    if total >= z:
        q = max(j for j in range(z) if sum(excess[: a - j]) >= z - j)
        marks = z // (z - q)
        return t, 2 * marks, [("regular", marks)]
    if t < 3:
        raise ValueError("Use the low-degree count")
    first = (total + 1) * (t + 3) + 3
    second = t + 3 + 2 * z
    types = []
    if first >= second:
        types.append(("shared", total + 1))
    if second >= first:
        types.append(("distinct", 1))
    return t - 1, max(first, second), types
