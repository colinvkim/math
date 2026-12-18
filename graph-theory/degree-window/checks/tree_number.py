"""Exact two-color tree Ramsey numbers in the range of §9.

Pass --edges a JSON file of unordered pairs of integers. Use --parts k L
to compute the maximum for given parts without constructing a tree.
"""

import argparse
import json
from bisect import bisect_right
from math import isqrt
from pathlib import Path

import networkx as nx


def check_parts(k, large):
    if k < 1 or large < 60 * k or 3 * large < 2 * k**2:
        raise ValueError("need 1 ≤ k and L ≥ max(60k, 2k²/3)")


def threshold(d):
    """Minimum small part for a partition with U_d ≥ 2d−1."""
    if d < 1:
        raise ValueError("need d ≥ 1")
    return d * (d + 2 + isqrt(8 * d - 5) + 1)


def last_true(k, test):
    lo, hi = 0, isqrt(k) + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if test(mid):
            lo = mid
        else:
            hi = mid
    return lo


def maximum(k, large):
    check_parts(k, large)
    m = last_true(k, lambda d: threshold(d) <= k)
    excess = 2 * m if m else int(large % 2 == 1 or k == 4)
    return {"k": k, "L": large, "m": m, "maximum": 2 * large - 1 + excess}


def profile_number(k, large, missing, counts):
    """Input the degree deficit and positive counts of grandchildren."""
    check_parts(k, large)
    if not 0 <= missing < k or any(a <= 0 for a in counts):
        raise ValueError("need 0 ≤ W < k and positive child counts")
    total = sum(counts)
    if total > k - 1 or (missing == 0 and total != k - 1) or (missing and not total):
        raise ValueError("the counts are incompatible with the bipartition")
    # Increasing order. Only counts above d outside the last d matter.
    values = sorted(counts)
    prefix = [0]
    for a in values:
        prefix.append(prefix[-1] + a)

    def works(d):
        i = bisect_right(values, d)
        j = len(values) - d
        return j > i and prefix[j] - prefix[i] - (j - i) * d >= 2 * d - 1

    cutoff = last_true(k, works)
    excess = 2 * max(0, cutoff - missing)
    if missing == cutoff == 0:
        m = len(values)
        excess = int(large % 2 == 1 or max(values, default=0) >= 3 or large <= (m - 1) * (m - 2))
    return {"k": k, "L": large, "W": missing, "D": cutoff, "R": 2 * large - 1 + excess}


def tree_number(tree):
    if len(tree) < 2 or not nx.is_tree(tree):
        raise ValueError("need a tree with at least two vertices")
    k, large = sorted(map(len, nx.bipartite.sets(tree)))
    check_parts(k, large)
    c = max(tree, key=tree.degree.__getitem__)
    missing = large - tree.degree[c]
    if missing >= k:
        return {"k": k, "L": large, "W": missing, "R": 2 * large - 1}
    a = [tree.degree[w] - 1 for w in tree[c] if tree.degree[w] > 1]
    return profile_number(k, large, missing, a)


def from_pairs(pairs):
    if not isinstance(pairs, list):
        raise ValueError("need a JSON array of edges")
    g = nx.Graph()
    for edge in pairs:
        if not (isinstance(edge, list) and len(edge) == 2 and all(type(v) is int for v in edge)):
            raise ValueError("each edge must be an array of two integers")
        u, v = edge
        if u == v or g.has_edge(u, v):
            raise ValueError("loops and repeated edges are not allowed")
        g.add_edge(u, v)
    return tree_number(g)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--parts", nargs=2, type=int, metavar=("k", "L"))
    group.add_argument("--edges", type=Path)
    args = parser.parse_args()
    try:
        if args.parts:
            result = maximum(*args.parts)
        else:
            result = from_pairs(json.loads(args.edges.read_text(encoding="utf-8")))
    except (ValueError, OSError) as error:
        parser.error(str(error))
    print(json.dumps(result))


if __name__ == "__main__":
    main()
