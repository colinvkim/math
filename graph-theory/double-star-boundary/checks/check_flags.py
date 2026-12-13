"""Verify the seven-vertex inequality with unbounded integers.

Uses only the Python standard library. No SDP or isomorphism library,
eigensystem, tolerance or numerical dual is used in this check.
"""

import json
from functools import cache
from itertools import combinations, permutations
from pathlib import Path

N = 7
BITS = 21
CASES = [
    # Certificate, total mass, maximum degree, nonedge codegree, strict cap.
    ("seven.json", 6300, 2998, 1803, False),
    ("near.json", 19467, 8967, 5250, False),
    ("half.json", 2814, 1407, 882, True),
]


def check(test, message):
    if not test:
        raise ValueError(message)


def pairs(k):
    return [(i, j) for j in range(k) for i in range(j)]


def bit(i, j):
    i, j = sorted((i, j))
    return 1 << (j * (j - 1) // 2 + i)


def relabel(order):
    return [bit(order[i], order[j]) for i, j in pairs(len(order))]


def select(value, masks):
    """Bits extracted in the indicated order, first mask least significant."""
    return sum(1 << i for i, mask in enumerate(masks) if mask & value)


@cache
def flags(t):
    """Classify all extensions of t fixed vertices, ordering free vertices optimally."""
    u = (N - t) // 2
    root_bits = len(pairs(t))
    extra_bits = len(pairs(t + u)) - root_bits
    images = [relabel([*range(t), *p])[root_bits:] for p in permutations(range(t, t + u))]
    minimum = [
        min(select(value << root_bits, masks) for masks in images)
        for value in range(1 << extra_bits)
    ]
    labels = sorted(set(minimum))
    return [labels.index(label) for label in minimum]


def matrix(data, d):
    """Check nonnegative scalar or form exact integral Gram matrix."""
    if d == 1:
        check(type(data) is int and data >= 0, "negative or nonintegral scalar")
        return [[data]]
    check(type(data) is list and len(data) > 0, "missing Gram rows")
    for row in data:
        check(type(row) is list and len(row) == d, "wrong row length")
        check(all(type(x) is int for x in row), "noninteger factor")
    columns = list(zip(*data, strict=True))
    return [[sum(x * y for x, y in zip(a, b, strict=True)) for b in columns] for a in columns]


def weights(t, root, marks, total, degree, common, edge_floor=None):
    if t % 2:
        check(marks == [], "expected an unweighted square")
        return [total // 21]
    check(type(marks) is list and len(marks) == 1, "expected one test")
    mark = marks[0]
    check(type(mark) is list and len(mark) in {1, 2}, "bad test")
    check(all(type(i) is int and 0 <= i < t for i in mark), "bad root index")
    check(len(set(mark)) == len(mark), "duplicate root")
    subset = sum(1 << i for i in mark)
    values = []
    for edges in range(1 << (N - 1)):
        hit = total if edges & subset == subset else 0
        if len(mark) == 1:
            values.append(degree - hit)
        elif root & bit(*mark):
            values.append(hit - (2 * common - degree if edge_floor is None else edge_floor))
        else:
            values.append(hit - common)
    return values


def extensions(t):
    """Indices of two flags on disjoint free lists with shared first t vertices."""
    u = (N - t) // 2
    end = t + 2 * u
    root_bits = len(pairs(t))
    left = flags(t)
    right = relabel([*range(t), *range(t + u, end)])[root_bits:]
    shift = len(pairs(t + u))
    for hi in range(1 << (len(pairs(end)) - shift)):
        j = left[select(hi << shift, right)]
        for lo, i in enumerate(left):
            yield (hi << shift) | (lo << root_bits), i, j


def tabulate(entries, total, degree, common, edge_floor=None, multiplier=1):
    """For each labeled 7-vertex graph, sum all fixed-label tests."""
    scores = [0] * (1 << BITS)
    for t, root, marks, data in entries:
        check(type(t) is int and 1 <= t <= 6, "invalid root count")
        check(type(root) is int and 0 <= root < 1 << len(pairs(t)), "invalid root graph")
        coeff = weights(t, root, marks, total, degree, common, edge_floor)
        if t != 6:
            coeff = [c * multiplier for c in coeff]
        gram = matrix(data, 1 + max(flags(t)))
        for partial, i, j in extensions(t):
            base = root | partial
            val = gram[i][j]
            for edges, weight in enumerate(coeff):
                scores[base | (edges << 15)] += val * weight
    return scores


def chunks(order):
    """Three blocks of seven bits give a fast exact relabeling table."""
    masks = relabel(order)
    return [[select(x << shift, masks) for x in range(128)] for shift in (0, 7, 14)]


def has_isolated_triangle(mask):
    for i, j, k in combinations(range(N), 3):
        triangle = bit(i, j) | bit(j, k) | bit(i, k)
        if (mask & triangle) != triangle:
            continue
        for x in range(N):
            if x not in (i, j, k) and not mask & (bit(x, i) | bit(x, j) | bit(x, k)):
                return True
    return False


def has_four_clique(mask):
    return any(
        all(mask & bit(i, j) for i, j in combinations(group, 2))
        for group in combinations(range(N), 4)
    )


def certify(scores, equality=False, k4free=False):
    # The transposition and full cycle generate the symmetric group.
    a, b, c = chunks([1, 0, 2, 3, 4, 5, 6])
    d, e, f = chunks([1, 2, 3, 4, 5, 6, 0])
    seen = bytearray(1 << BITS)
    sizes = []
    worst = None
    zeros = isolated = excluded = 0
    worst_isolated = None
    for root in range(1 << BITS):
        if seen[root]:
            continue
        orbit = [root]
        seen[root] = 1
        total = 0
        for m in orbit:
            total += scores[m]
            i, j, k = m & 127, (m >> 7) & 127, m >> 14
            for y in (a[i] | b[j] | c[k], d[i] | e[j] | f[k]):
                if not seen[y]:
                    seen[y] = 1
                    orbit.append(y)
        size = len(orbit)
        check(5040 % size == 0, "invalid group orbit")
        sizes.append(size)
        if k4free and has_four_clique(root):
            excluded += 1
            continue
        check(total <= 0 if equality else total < 0, f"failed mask {root}, orbit sum {total}")
        if equality:
            zeros += int(total == 0)
            if has_isolated_triangle(root):
                check(total < 0, f"isolated triangle survived at {root}")
                isolated += 1
                value = total * (5040 // size)
                if worst_isolated is None or value > worst_isolated:
                    worst_isolated = value
        value = total * (5040 // size)
        worst = value if worst is None else max(worst, value)
    check(sum(sizes) == 1 << BITS, "incomplete orbit coverage")
    check(len(sizes) == 1044, "incorrect orbit count")
    print("labeled graphs", sum(sizes), "orbits", len(sizes), "max permutation sum", worst)
    if k4free:
        check(excluded == 359, "K4 orbit count")
        print("K4-free orbits", len(sizes) - excluded)
    if equality:
        check(zeros == 199 and isolated > 0, "unexpected equality count")
        print("zero orbits", zeros, "triangle plus isolate", isolated, "max", worst_isolated)


def boundary(path, a, b, *, k4free=False):
    data = json.loads(Path(path).read_text())
    check(data["edge"] == [a, b] and a >= 2 * b > 0, "wrong edge constraint")
    scale = data["multiplier"]
    check(type(scale) is int and scale > 0, "bad multiplier")
    print(Path(path).name, len(data["rows"]), "rows, minimum edge codegree", a, "/", b)
    certify(tabulate(data["rows"], 21 * b, 10 * b, 6 * b, a, scale), equality=True, k4free=k4free)


def main():
    for name, total, degree, common, strict_cap in CASES:
        check(2 * degree < total or (strict_cap and 2 * degree == total), "invalid cap")
        check(total % 21 == 0 and 0 < common < degree, "invalid parameters")
        entries = json.loads(Path(__file__).with_name(name).read_text())
        print(name, len(entries), "tests", total, degree, common, "strict cap", strict_cap)
        certify(tabulate(entries, total, degree, common))
    boundary(Path(__file__).with_name("tangent.json"), 8, 3)
    boundary(Path(__file__).with_name("quad.json"), 2, 1, k4free=True)


if __name__ == "__main__":
    main()
