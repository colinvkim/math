"""Enumerate the bistar containment and degree tests up to order eight.

Every graph on eight vertices is a one-vertex extension of some
seven-vertex graph in the NetworkX graph atlas. Repetitions are harmless.
The containment test tries all ways of fixing the first set of leaves.
"""

from functools import cache

import networkx as nx


def require(ok, case):
    if not ok:
        raise ValueError(case)


def graphs(q, atlas):
    for g in atlas:
        if len(g) != min(q, 7):
            continue
        rows = tuple(sum(1 << y for y in g[x]) for x in range(len(g)))
        if q <= 7:
            yield rows
        else:
            for mask in range(1 << 7):
                yield (*[r | (((mask >> i) & 1) << 7) for i, r in enumerate(rows)], mask)


def check(q, atlas):
    splits = [(t - b, b) for t in range(4, q + 1) for b in range(2, t // 2 + 1)]
    bits = {p: 1 << i for i, p in enumerate(splits)}

    @cache
    def branches(x_pool, y_pool):
        result = 0
        leaves = x_pool
        while leaves:
            a = leaves.bit_count() + 1
            b_max = (y_pool & ~leaves).bit_count() + 1
            for b in range(2, min(a, b_max) + 1):
                result |= bits[a, b]
            leaves = (leaves - 1) & x_pool
        return result

    thresholds = dict.fromkeys(splits, q + 1)
    count = positive = 0
    for red in graphs(q, atlas):
        count += 1
        blue = tuple((1 << q) - 1 - (1 << i) - r for i, r in enumerate(red))
        cap = max(r.bit_count() for r in blue)
        if 0 < 2 * cap < q:
            common = min(
                (blue[i] & blue[j]).bit_count()
                for i, r in enumerate(red) for j in range(i) if (r >> j) & 1
            )
            require(67 * common < 42 * cap, (q, blue, cap, common))
            if common:
                positive += 1
        found = 0
        for x, row in enumerate(red):
            for y in range(x):
                if (row >> y) & 1:
                    a = row ^ (1 << y)
                    b = red[y] ^ (1 << x)
                    found |= branches(a, b) | branches(b, a)
        for pair, mask in bits.items():
            if not found & mask:
                thresholds[pair] = min(thresholds[pair], cap + 1)

    cases = parity = different = 0
    for (a, b), need in thresholds.items():
        ell = a + b
        balanced = thresholds[(ell + 1) // 2, ell // 2]
        for s in range(1, q + 1):
            eta = int(a % 2 == s % 2 == 0 and (s - 2) ** 2 < a * (s - b))
            expected = s >= balanced or a + s - eta > q
            require((s >= need) == expected, (q, a, b, s, need, balanced, eta))
            cases += 1
            parity += int(not expected and a + s > q)
            different += int(s >= need and s < balanced)
            if a >= s and 67 * b <= 25 * s + 42:
                require((s >= need) == (a + s - eta > q), ("unbalanced", q, a, b, s))
            if s <= ell and 67 * ell <= 92 * s + 42:
                require((s >= balanced) == (2 * s - 1 > q), ("balanced", q, a, b, s))
    return count, positive, cases, parity, different


if __name__ == "__main__":
    atlas = nx.graph_atlas_g()
    values = [check(q, atlas) for q in range(4, 9)]
    require([x[0] for x in values] == [11, 34, 156, 1044, 1044 * 128], "atlas")
    totals = tuple(map(sum, zip(*values, strict=True)))
    require(min(totals) > 0, totals)
    print("graphs, positive floors, comparisons, parity decisions, larger splits", totals)
