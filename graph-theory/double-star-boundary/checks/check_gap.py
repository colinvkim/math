"""Exact exclusions for the first positive rounding gap in §10.

All arithmetic in the verification uses Python integers. A vector of
variables is ordered as 105 symmetric means, 42 half sums and 210
one-sided bounds. The last 252 variables are integral.
"""

import gzip
import json
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

V = range(7)
E = list(combinations(V, 2))
T = list(combinations(V, 3))
J = [(i, k) for i, k in combinations(range(21), 2) if set(E[i]) & set(E[k])]
HALF = [(a, b) for a in V for b in V if a != b]
DIR = []
for i, k in J:
    for left, r in ((i, k), (k, i)):
        (a,) = set(E[left]) - set(E[r])
        (b,) = set(E[left]) & set(E[r])
        (c,) = set(E[r]) - set(E[left])
        DIR.append((a, b, c))
GEN = [[int(a in e) + 4 * int(e == f) for e in E] for a in V for f in E if a not in f] + [
    [int(len(set(e) & set(f)) == 1) for e in E] for f in E
]


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


@cache
def choices(room, total):
    """All allocations of total with the specified nonnegative upper bounds."""
    if not room:
        return [()] if total == 0 else []
    return [
        (x, *tail) for x in range(min(room[0], total) + 1) for tail in choices(room[1:], total - x)
    ]


@cache
def relabelings(deg):
    cells = [[i for i in V if deg[i] == s] for s in sorted(set(deg))]
    return [
        tuple(u for block in blocks for u in block)
        for blocks in product(*(permutations(c) for c in cells))
    ]


def patterns(p):
    """Enumerate the multigraph W in nondecreasing order of degrees."""
    values = [w for w in range((p + 9) // 10, 3 * p // 5 + 1) if (w - 2 * p) % 3 == 0]
    for deg in combinations_with_replacement(values, 7):
        if sum(deg) == 2 * p:
            yield from fill(p, deg)


def fill(p, deg):
    a = [[(p + x + y) % 2 if i != j else 0 for j, y in enumerate(deg)] for i, x in enumerate(deg)]
    residual = [t - sum(r) for t, r in zip(deg, a, strict=True)]
    if any(t < 0 or t % 2 for t in residual):
        return
    d = [t // 2 for t in residual]

    def search(i):
        if i == 6:
            if d[i]:
                return
            w = tuple(a[b][c] for b, c in E)
            if not any(all(x or not y for x, y in zip(w, v, strict=True)) for v in GEN):
                return
            for f in relabelings(deg):
                for t, (b, c) in zip(w, E, strict=True):
                    if a[f[b]][f[c]] > t:
                        return
                    if a[f[b]][f[c]] < t:
                        break
            yield w
            return
        for vals in choices(tuple(d[i + 1 :]), d[i]):
            for j, v in enumerate(vals, i + 1):
                a[i][j] += 2 * v
                a[j][i] += 2 * v
                d[j] -= v
            # A swap of two untouched columns agreeing on the prefix
            # cannot increase the lexicographically greatest labeling.
            if not any(
                deg[b] == deg[b + 1] and a[b][:i] == a[b + 1][:i] and a[i][b] < a[i][b + 1]
                for b in range(i + 1, 6)
            ):
                yield from search(i + 1)
            for j, v in enumerate(vals, i + 1):
                a[i][j] -= 2 * v
                a[j][i] -= 2 * v
                d[j] += v

    yield from search(0)


def degrees(w):
    return tuple(sum(v for e, v in zip(E, w, strict=True) if a in e) for a in V)


def group(w):
    """Permutations of all variables induced by automorphisms of W."""
    images = []
    for f in relabelings(degrees(w)):
        e = [E.index(tuple(sorted((f[a], f[b])))) for a, b in E]
        if any(w[i] != w[t] for i, t in enumerate(e)):
            continue
        z = [J.index(tuple(sorted((e[i], e[k])))) for i, k in J]
        h = [105 + HALF.index((f[a], f[b])) for a, b in HALF]
        m = [147 + DIR.index((f[a], f[b], f[c])) for a, b, c in DIR]
        images.append(tuple(z + h + m))
    require(images, "missing identity")
    return images


def common(i, k):
    return [
        t
        for t, (r, s) in enumerate(J)
        if (i == r and set(E[s]).isdisjoint(E[k])) or (i == s and set(E[r]).isdisjoint(E[k]))
    ]


SIDES = [common(a, b) for i, k in J for a, b in [(i, k), (k, i)]]
BOTH = [SIDES[2 * t] + SIDES[2 * t + 1] for t in range(105)]


def magnitude():
    # This vector times the common-count matrix is 24 times its first
    # coordinate row. The other rows follow by permuting the seven points.
    # fmt: off
    inverse = [
        3, -1, -1, -1, -1, -7, 3, 3, 3, 3, -1, -1, -1, -1, -7,
        3, 3, 3, 3, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1,
        1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1,
        1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -3, 1, 1, 1,
        -1, -1, -3, 1, 1, 1, -1, -3, 1, 1, 1, -3, 1, 1, 1,
        -1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1,
        1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    ]
    # fmt: on
    v = [0] * 105
    for x, row in zip(inverse, BOTH, strict=True):
        for i in row:
            v[i] += x
    require(v == [24] + [0] * 104 and sum(map(abs, inverse)) <= 144, "inverse")


def problem(w, g, j):
    """Derive size offsets, then all initial inequalities Mx <= b."""
    order, loss = divmod(483 * g - 105 * j, 230)
    require(loss == 2 * sum(w), "slack")
    shift, u = divmod(order, 21)
    cap = g - 10 * shift
    c0 = (j - 3 * cap) // 2
    q = 4 * cap - 5 * u - 5 * c0
    r = [(6 * q - 2 * u - d) // 3 for d in degrees(w)]
    y = [(v + r[a] + r[b] - q) // 2 for v, (a, b) in zip(w, E, strict=True)]
    require(sum(y) == u and tuple(r) == degrees(y), "offset sum")
    require(all(2 * y[t] - r[a] - r[b] + q == w[t] for t, (a, b) in enumerate(E)), "W")
    budget = [cap - sum(y[t] for t, e in enumerate(E) if set(e).isdisjoint(f)) for f in E]
    triples = [tuple(sorted(set(E[i]) | set(E[k]))) for i, k in J]
    demand = {
        t: u + c0 - sum(y[left] for left, e in enumerate(E) if set(e).isdisjoint(t)) for t in T
    }
    require(all(abs(x) <= 100 for x in demand.values()), "size of common floor")
    require(4 * sum(budget) - 3 * sum(demand.values()) == sum(w), "total error")
    # Degree, common, bounds on both kinds of integers, and their relation.
    rows = []
    for i, b in enumerate(budget):
        rows.append(({t: 1 for t, pair in enumerate(J) if i in pair}, b))
    for t, tri in enumerate(triples):
        rows.append(({i: -1 for i in BOTH[t]}, -demand[tri]))
    for t, (a, b) in enumerate(HALF):
        row = {
            i: -1
            for i, (left, k) in enumerate(J)
            if set(E[left]) & set(E[k]) == {a} and b in set(E[left]) | set(E[k])
        }
        rows.append(({105 + t: 1, **row}, 0))
    for t, side in enumerate(SIDES):
        rows.append(({147 + t: 1, **{i: -1 for i in side}}, 0))
    for t, ab in enumerate(HALF):
        row = {147 + i: 1 for i, abc in enumerate(DIR) if abc[:2] == ab}
        rows.append(({105 + t: -4, **row}, 0))
    for sign in [-1, 1]:
        for t, tri in enumerate(triples):
            rows.append(({147 + 2 * t: sign, 148 + 2 * t: sign}, sign * demand[tri]))
    # The five contributions in a half sum to four times its degree.
    for a in V:
        d = sum(demand[t] for t in T if a in t)
        rows.append(({105 + i: -1 for i, (_, b) in enumerate(HALF) if b == a}, -((d + 3) // 4)))
    # A triangle of rigid labels pays at least one for odd K.
    for tri in T:
        row = Counter({105 + i: 1 for i, ab in enumerate(HALF) if set(ab) < set(tri)})
        for t, abc in enumerate(triples):
            if abc == tri:
                row.subtract(BOTH[t])
        k = sum(budget[i] for i, e in enumerate(E) if set(e) < set(tri)) - 3 * demand[tri]
        rows.append((dict(row), k - k % 2))
    return rows


def combination(proof, rows, c, bound):
    """Check one rounded nonnegative combination, using |x_i| <= 5000."""
    scale, factors = proof
    require(type(scale) is int and scale > 0, "scale")
    diff = Counter({i: -scale * t for i, t in c.items()})
    value = 0
    for i, weight in factors:
        require(type(i) is int and 0 <= i < len(rows), "row")
        require(type(weight) is int and weight > 0, "weight")
        a, b = rows[i]
        for k, v in a.items():
            diff[k] += weight * v
        value += weight * b
    cost = sum(map(abs, diff.values()))
    require(value + 5000 * cost < scale * (bound + 1), "invalid combination")


def verify(steps, rows, images):
    """An integer inequality may also follow by refuting its negation."""
    for step in steps[:-1]:
        terms, bound, derivation, length = step
        c = dict(terms)
        require(
            type(bound) is int
            and all(type(i) is int and 105 <= i < 357 and type(t) is int for i, t in c.items()),
            "integral form",
        )
        kind, proof = derivation
        if kind == "lp":
            combination(proof, rows, c, bound)
        else:
            require(kind == "child", "derivation")
            extra = ({i: -v for i, v in c.items()}, -bound - 1)
            fixed = [f for f in images if all(c.get(f[i], 0) == v for i, v in c.items())]
            verify(proof, rows + [extra], fixed)
        orbit = sorted({tuple(c.get(i, 0) for i in f) for f in images})
        require(len(orbit) == length, "orbit")
        for vec in orbit:
            rows.append(({i: t for i, t in enumerate(vec) if t}, bound))
    flag, proof = steps[-1]
    require(flag == "end", "missing contradiction")
    combination(proof, rows, {}, -1)


def main():
    magnitude()
    cuts, proofs = json.loads(gzip.decompress(Path(__file__).with_name("gap.json.gz").read_bytes()))
    for cut in cuts:
        require(all(type(v) is int for v in cut), "integer cut")
        require(min(dot(cut, gen) for gen in GEN) >= 0, "dual cone")
    witnesses = {(tuple(w), g): proof for w, g, proof in proofs}
    counts = Counter()
    for p in range(1, 33):
        for w in patterns(p):
            counts["patterns"] += 1
            if any(dot(w, cut) < 0 for cut in cuts):
                continue
            counts["survivors"] += 1
            if p == 21 and w == (1,) * 21:
                counts["written"] += 1
                continue
            images = group(w)
            for g in range(10):
                for j in range(g % 2, 46, 2):
                    if (483 * g - 105 * j) % 230 == 2 * p:
                        verify(witnesses.pop((w, g)), problem(w, g, j), images)
                        counts["exclusions"] += 1
    require(not witnesses and len(proofs) == counts["exclusions"], "unused proof")
    print(dict(counts))


if __name__ == "__main__":
    main()
