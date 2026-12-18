"""Symbolic and vertex checks for the plateaux at the Kneser cap."""

from collections import Counter
from itertools import combinations

LABELS = tuple(f"{i}{j}" for i, j in combinations(range(7), 2))

# Key = total slack D. Values = 2*b_min, slack multigraph and perfect joins.
CASES = {
    11: (-1, "01 02 03 04 05 06 12 13 14 15 16", ""),
    12: (-2, "02 03 04 05 12 13 14 15 24 25 34 35", "0212 0313 2434 2535 0405 1415"),
    13: (-1, "01 02 02 12 12 13 23 04 24 05 06 15 16", "0223 1224 0205 1215"),
    14: (-2, "03 04 05 06 12 14 15 16 23 25 26 34 36 45", "0323 3445 0406 1636 1214 0515 2526"),
    15: (-1, "02 02 03 03 12 12 13 13 23 05 06 15 16 24 34", "0205 0306 1215 1316 0212"),
    18: (
        -2,
        "01 01 02 02 12 12 05 05 14 14 23 23 03 04 13 15 24 25",
        "0112 0103 0204 1315 0224 1225",
    ),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check(total, twice_b, multiset, joins):
    g = total - 10
    edges = multiset.split()
    require(len(edges) == total and set(edges) <= set(LABELS), "slacks")
    ell = Counter(edges)
    d = Counter("".join(edges))
    require(all(d[i] % 4 == 2 * (g % 2) for i in "0123456"), "slack degree")
    # x[e] = a + y[e], n = 10a + g, N = 21a + 2g - 1
    y = {e: (d[e[0]] + d[e[1]]) // 4 - ell[e] - 1 for e in LABELS}
    require(sum(y.values()) == 2 * g - 1, "order")
    extra = {e: set() for e in LABELS}
    for join in joins.split():
        e, f = join[:2], join[2:]
        require(e != f and y[e] == y[f] and f not in extra[e], "perfect matching")
        require(set(e) & set(f), "mandatory join")
        extra[e].add(f)
        extra[f].add(e)
    full = {e: {f for f in LABELS if set(e).isdisjoint(f)} for e in LABELS}
    floor = (g - twice_b) // 2 - 1
    require(2 * floor == g - twice_b - 2, "integral common bound")
    worst = 1000
    for e in LABELS:
        require(len(full[e]) == 10, "degree slope")
        base = sum(y[h] for h in full[e])
        require(base + ell[e] == g and len(extra[e]) <= ell[e], "degree intercept")
        require(4 * 32 + base >= floor, "same class floor for a >= 32")
        for f in LABELS:
            if f == e or f in full[e]:
                continue
            shared = full[e] & full[f]
            require(len(shared) == 6, "common slope")
            count = sum(y[h] for h in shared)
            count += len(extra[e] & full[f]) + len(extra[f] & full[e])
            require(count >= floor, f"common intercept for {total}, {e}, {f}")
            worst = min(worst, count - floor)
    print("D", total, "offsets", sorted(set(y.values())), "minimum spare", worst)
    # Independent expanded-graph check. No use of the intercept formula.
    a = 40
    n = 10 * a + g
    m = (n + twice_b) // 2 - 1
    N = 21 * a + 2 * g - 1
    require(min(y.values()) > -32, "class size")
    labels = [(e, i) for e in LABELS for i in range(a + y[e])]
    require(len(labels) == N, "sample order")
    adj = [0] * N
    for i, (e, u) in enumerate(labels):
        for j, (f, v) in enumerate(labels[:i]):
            if set(e).isdisjoint(f) or (f in extra[e] and u == v):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    require(max(map(int.bit_count, adj)) <= n, "sample max degree")
    minimum = min(
        (x & z).bit_count()
        for i, x in enumerate(adj)
        for j, z in enumerate(adj[:i])
        if not (x >> j) & 1
    )
    require(minimum >= N - n - m - 1, "sample nonedge")


if __name__ == "__main__":
    require(sorted(CASES) == [11, 12, 13, 14, 15, 18], "list")
    for key, data in CASES.items():
        check(key, *data)
