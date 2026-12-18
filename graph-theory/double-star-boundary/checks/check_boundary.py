"""Exact eight-position check. Only the Python standard library is needed.

An orbit here means an isomorphism class on the indicated number of
positions. The seven-position census is by explicit permutations. At
order eight, identify extensions by prefix automorphisms and by moving
the last position. All score accumulators are Python integers.
"""

import argparse
import gzip
import json
from array import array
from collections import defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def length(k):
    return k * (k - 1) // 2


def bit(i, j):
    return 1 << (length(max(i, j)) + min(i, j))


def pairs(n):
    return [(i, j) for j in range(n) for i in range(j)]


def moved(mask, order):
    return sum(bit(i, j) for i, j in pairs(len(order)) if mask & bit(order[i], order[j]))


def subsums(weights):
    vals = [0]
    for w in weights:
        vals.extend([x + w for x in vals])
    return vals


def prefix():
    """Record the orbit of each seven-position prefix and how to undo its labeling."""
    n = 1 << 21
    index = array("h", [-1]) * n
    undo = array("H", [0]) * n
    group = list(permutations(range(7)))
    # A permutation sends vertex i of the representative to vertex p[i].
    image = [[bit(p[i], p[j]) for p in group] for i, j in pairs(7)]
    back = [bytes(subsums(1 << p.index(i) for i in range(7))) for p in group]
    roots, sizes, stabilizers = [], [], []
    for g in range(n):
        if index[g] >= 0:
            continue
        positions = [images for j, images in enumerate(image) if (g >> j) & 1]
        orbit = list(map(sum, zip(*positions, strict=True))) if positions else [0] * 5040
        fixed = []
        for j, h in enumerate(orbit):
            if h == g:
                fixed.append(j)
            index[h] = len(roots)
            undo[h] = j
        roots.append(g)
        stabilizers.append(fixed)
        sizes.append(5040 // len(fixed))
    require(len(roots) == 1044 and sum(sizes) == n, "seven-position census")
    return index, undo, back, roots, sizes, stabilizers


def census():
    index, undo, back, roots, sizes, stabilizers = prefix()
    count = len(roots) * 128
    parent = list(range(count))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    def join(i, j):
        a, b = find(i), find(j)
        if a != b:
            parent[max(a, b)] = min(a, b)

    # On moving position 7 to i, its other six bits become prefix bits.
    swaps = []
    for i in range(7):
        clear = sum(bit(i, j) for j in range(7) if j != i)
        insert = subsums(bit(i, j) if i != j else 0 for j in range(7))
        swaps.append((i, clear, insert))
    for a, g in enumerate(roots):
        for j in stabilizers[a]:
            for v, z in enumerate(back[j]):
                join(128 * a + v, 128 * a + z)
        for i, clear, insert in swaps:
            rest = g & ~clear
            neighbors = sum(1 << j for j in range(7) if i != j and g & bit(i, j))
            for v, add in enumerate(insert):
                h = rest | add
                links = neighbors | (v & (1 << i))
                join(128 * a + v, 128 * index[h] + back[undo[h]][links])

    cent = [i for i in range(count) if find(i) == i]
    names = [roots[i >> 7] + ((i & 127) << 21) for i in cent]
    ids = {p: i for i, p in enumerate(cent)}
    ext = [ids[find(i)] for i in range(count)]
    volumes = [0] * len(cent)
    for i, j in enumerate(ext):
        volumes[j] += sizes[i >> 7]
    require(len(cent) == 12346 and sum(volumes) == 1 << 28, "eight-position census")
    require(all(n > 0 and 40320 % n == 0 for n in volumes), "orbit-stabilizer")

    # Generic lookup used by the score and Kneser checks.
    def lookup(g):
        h = g & 2097151
        return ext[128 * index[h] + back[undo[h]][g >> 21]]

    return lookup, ext, names, volumes, roots, stabilizers


def kneser(lookup):
    """Enumerate multisets of eight edges of K7, forming disjointness graphs."""
    labels = [2**i + 2**j for i, j in combinations(range(7), 2)]
    seen = set()

    def visit(edges, g, start):
        k = len(edges)
        if k == 8:
            seen.add(lookup(g))
            return
        first = 1 << length(k)
        for j in range(start, len(labels)):
            a = labels[j]
            v = sum(1 << i for i, x in enumerate(edges) if not x & a)
            visit((*edges, a), g | (first * v), j)

    # Relabel K7 so that one sampled edge is the pair {0,1}.
    visit((labels[0],), 0, 0)
    require(len(seen) == 612, "Kneser support")
    return seen


@cache
def flags(t, u):
    """Return extension representatives and their multiplicities."""
    start = length(t)
    count = 1 << (length(t + u) - start)
    group = [(*range(t), *p) for p in permutations(range(t, t + u))]
    hist = defaultdict(int)
    for mask in range(count):
        hist[min(moved(mask << start, p) for p in group)] += 1
    out = []
    for code, mult in sorted(hist.items()):
        shift = [*range(t), *range(t + u, t + 2 * u)]
        other = sum(bit(shift[i], shift[j]) for i, j in pairs(t + u) if code & bit(i, j))
        out.append((code, other, mult))
    return out


def gram(rows, d):
    require(type(rows) is list and rows, "empty factor")
    for row in rows:
        require(type(row) is list and len(row) == d, "factor width")
        require(all(type(z) is int for z in row), "nonintegral factor")
    columns = list(zip(*rows, strict=True))
    return [
        [sum(x * y for x, y in zip(c, b, strict=True)) for b in columns[: i + 1]]
        for i, c in enumerate(columns)
    ]


def read(path):
    raw = path.read_bytes()
    data = json.loads(gzip.decompress(raw))
    rows, mu = data["rows"], data["multiplier"]
    require(type(mu) is int and mu > 0, "multiplier")
    groups = defaultdict(list)
    for k, t, a, marks, B in rows:
        require(type(k) is int and k == 8, "sample size")
        require(type(t) is int and t in (4, 5, 7), "root count")
        require(type(a) is int and 0 <= a < 1 << length(t), "root graph")
        u, extra = divmod(k - t, 2)
        require(type(marks) is list and len(marks) == extra, "marks")
        mark = ()
        if extra:
            mark = marks[0]
            require(type(mark) is list and len(mark) in (1, 2), "mark type")
            require(all(type(i) is int and 0 <= i < t for i in mark), "root index")
            require(len(set(mark)) == len(mark), "repeated root index")
        if not u:
            require(type(B) is int and B >= 0, "negative scalar")
        groups[k, t, a].append((mark, B))
    require(
        [(t, sum(1 for r in rows if r[1] == t)) for t in (4, 5, 7)]
        == [(4, 11), (5, 223), (7, 7982)],
        "row counts",
    )
    # Boundary.EightTest subtracts one unit from each of these two rows.
    for mask, mark in [(0, [0]), (1, [0, 2])]:
        require(
            sum(w for key, w in groups[8, 7, mask] if key == mark) >= 1,
            "missing distinguished scalar",
        )
    print("sha256", sha256(raw).hexdigest(), "rows", len(rows), flush=True)
    return groups, mu


def coefficients(group, t, u, a):
    d = len(flags(t, u))
    for mark, rows in group:
        M = gram(rows, d) if u else [[rows]]
        if not mark:
            yield 0, 1, 0, M
        elif len(mark) == 1:
            yield 1 << mark[0], 10, -21, M
        else:
            yield sum(1 << i for i in mark), -2 if a & bit(*mark) else -6, 21, M


def score(groups, lookup):
    """Sum scores on distinct labeled masks. Separate scalars from squares."""
    tables = ([0] * 12346, [0] * 12346)
    for (k, t, a), group in groups.items():
        u, extra = divmod(k - t, 2)
        out = tables[int(u > 0)]
        basis = flags(t, u)
        factors = list(coefficients(group, t, u, a))
        # Free permutations and exchange of the lists preserve every score.
        # Hidden edges are those not used by the flags or the marked test.
        hidden = [bit(i, j) for i in range(t, t + u) for j in range(t + u, t + 2 * u)]
        if extra:
            hidden.extend(bit(i, k - 1) for i in range(t, k - 1))
        choices = subsums(hidden)
        width = (1 << t) if extra else 1
        last = [x << length(k - 1) for x in range(width)]
        for i, (left, _, wi) in enumerate(basis):
            for j, (_, right, wj) in enumerate(basis[: i + 1]):
                mult = wi * wj * (1 if i == j else 2)
                base = a | left | right
                vals = [0] * width
                for req, lo, bump, M in factors:
                    value = M[i][j] * mult
                    vals[0] += lo * value
                    if bump:
                        vals[req] += bump * value
                step = 1
                while step < width:
                    for b in range(step, width, 2 * step):
                        for x in range(b, b + step):
                            vals[x] += vals[x - step]
                    step *= 2
                for mask, v in zip(last, vals, strict=True):
                    if not v:
                        continue
                    part = base | mask
                    for z in choices:
                        out[lookup(part | z)] += v
    return tables


def witnesses(groups, roots, stabilizers, ext, allowed):
    """Positive scalar tests for every supported degree and distinguishable nonedge."""
    group = list(permutations(range(7)))
    types, singles, doubles = 0, 0, 0
    for i, g in enumerate(roots):
        if not any(dest in allowed for dest in ext[128 * i : 128 * (i + 1)]):
            continue
        types += 1
        positive = set()
        for mark, weight in groups.get((8, 7, g), []):
            if weight > 0:
                for j in stabilizers[i]:
                    p = group[j]
                    positive.add(tuple(sorted(p[x] for x in mark)))
        for a in range(7):
            require((a,) in positive, "missing degree test")
            singles += 1
        for a, b in pairs(7):
            if g & bit(a, b):
                continue
            if any(bool(g & bit(a, z)) != bool(g & bit(b, z)) for z in range(7) if z not in (a, b)):
                require((a, b) in positive, "missing distinguished nonedge test")
                doubles += 1
    print("supported prefixes", types, "degree marks", singles, "pair marks", doubles)
    require((types, singles, doubles) == (199, 1393, 1842), "prefix check")


def stability(groups, multiplier, gap):
    """Bound the total possible cost of relaxing all marked inequalities."""
    cap = 0
    weights = []
    for (_, t, _), rows in groups.items():
        for mark, value in rows:
            if not mark:
                continue
            if t == 7 and value > 0:
                weights.append(value)
            if type(value) is int:
                bound = value
            else:
                bound = multiplier * sum(max(z * z for z in row) for row in value)
            cap += bound
    require(gap > 0 and weights and 0 < cap, "missing stability scale")
    require(40320 * cap <= 10**9 * gap, "permutation gap too small")
    require(cap <= 10**9 * min(weights), "small scalar weight")
    print("stability bounds verified", cap, min(weights), gap)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "path", type=Path, nargs="?", default=Path(__file__).with_name("boundary.json.gz")
    )
    groups, multiplier = read(parser.parse_args().path)
    lookup, ext, names, volumes, roots, stabilizers = census()
    allowed = kneser(lookup)
    print("orbits", len(names), "Kneser", len(allowed), flush=True)
    witnesses(groups, roots, stabilizers, ext, allowed)
    scalar, square = score(groups, lookup)
    totals = [x + multiplier * y for x, y in zip(scalar, square, strict=True)]
    totals = [v * (40320 // count) for v, count in zip(totals, volumes, strict=True)]
    require(
        all((v == 0 if i in allowed else v < 0) for i, v in enumerate(totals)),
        "failed permutation test",
    )
    outside = max(v for v in totals if v < 0)
    print("zero", totals.count(0), "negative", len(totals) - totals.count(0))
    stability(groups, multiplier, -outside)
    print("max negative", outside)
    print("sum of totals", sum(totals))
    print("an attaining mask", names[totals.index(outside)])
    digest = sha256("".join(f"{v}\n" for v in sorted(totals)).encode()).hexdigest()
    print("orbit totals sha256", digest)


if __name__ == "__main__":
    main()
