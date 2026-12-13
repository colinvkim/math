"""Deletion to an induced star forest with bounded degrees, including isolates."""

from functools import lru_cache

import networkx as nx


def parts(tree):
    if not nx.is_tree(tree) or tree.is_directed() or tree.is_multigraph() or len(tree) < 2:
        raise ValueError("Expected a simple tree on at least two vertices")
    return tuple(sorted(nx.bipartite.sets(tree), key=len))


def worst(a, b, cap):
    """Sharp maximum of the minimum independent deletion cost."""
    if not (1 <= a <= b and cap >= 1):
        raise ValueError("Require 1 <= a <= b and positive cap")
    if cap < b // a:
        return a
    return min(a - 1, max(a - cap, a // 2, (b - cap + 1) // 2))


def universal_degree(a, b, h):
    """Sharp degree bound for fixed deficit h>=1. None means no such bound."""
    if not (1 <= a <= b and h >= 1):
        raise ValueError("Require 1 <= a <= b and positive deficit")
    if a == 1:
        return b - 1
    p = h + 1
    return max(p, b - 2 * a + 2 * p) - 1 if a >= 2 * p - 1 else None


def encode(tree, root):
    """Unlabelled rooted shape. Inspect tree validity before calling."""

    def visit(u, parent):
        return tuple(sorted(visit(v, u) for v in tree[u] if v != parent))

    return visit(root, None)


@lru_cache(maxsize=50000)
def states(shape, cap, independent=True):
    """Minimum costs if root is deleted, kept, isolated, or accepts one extra leaf."""
    if not shape:
        return 1, 0, 0, 0
    deleted = 1
    isolated = 0
    savings = []
    leaf = 0
    for branch in shape:
        cut, keep, alone, extend = states(branch, cap, independent)
        deleted += keep if independent else min(keep, cut)
        isolated += cut
        if cut > alone:
            savings.append(cut - alone)
        leaf = max(leaf, cut - extend)
    savings.sort(reverse=True)
    center = sum(savings[:cap])
    extendable = center - (savings[cap - 1] if len(savings) >= cap else 0)
    return deleted, isolated - max(center, leaf), isolated, isolated - extendable


def cost(tree, cap, independent=True):
    small, _ = parts(tree)
    if cap < 1:
        raise ValueError("Positive star degree required")
    return min(states(encode(tree, next(iter(small))), cap, independent)[:2])


def degree(tree, h):
    """Least guaranteed remaining degree after boundedly many deletions."""
    x, _ = parts(tree)
    if h < 0:
        raise ValueError("Nonnegative deficit required")
    budget = max(0, len(x) - 1 - h)
    shape = encode(tree, next(iter(x)))
    for r in range(1, max(dict(tree.degree).values()) + 1):
        if min(states(shape, r)[:2]) <= budget:
            return r - 1
    return None
