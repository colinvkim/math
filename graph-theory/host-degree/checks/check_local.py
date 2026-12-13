"""Test the circular graphs and the near-regular obstructions for double stars."""

from itertools import combinations
from math import gcd

if not __debug__:
    raise RuntimeError("run this check without -O")


def connect(graph, i, j):
    assert i != j and not (graph[i] >> j) & 1 and not (graph[j] >> i) & 1
    graph[i] |= 1 << j
    graph[j] |= 1 << i


def circle(h, q):
    graph = [0] * q
    for i in range(q):
        for t in range(1, (h - 1) // 3 + 1):
            connect(graph, i, (i + t) % q)
    if h % 3 == 0:
        step = h // 3
        count = gcd(q, step)
        length = q // count
        for i in range(count):
            cycle = [(i + j * step) % q for j in range(length)]
            for j in range(0, length, 2):
                connect(graph, cycle[j], cycle[(j + 1) % length])
    return graph


def complement(delta, missing):
    # x = 0, then A = [1, missing), then B
    graph = [0] * (delta + missing)
    for i in range(1, missing):
        connect(graph, 0, i)
        for t in range(missing - 1):
            pos = ((i - 1) * (missing - 1) + t) % delta
            connect(graph, i, missing + pos)
    c, extra = divmod((missing - 1) ** 2, delta)
    r = missing - c
    assert 1 <= r < delta and extra % 2 == 0
    if r == 1:
        for i in range(extra, delta, 2):
            connect(graph, missing + i, missing + i + 1)
    else:
        for i in range(delta):
            for step in range(1, r // 2 + 1):
                if step == 1 and i < extra and i % 2 == 0:
                    continue
                connect(graph, missing + i, missing + (i + step) % delta)
        if r % 2:
            for i in range(delta // 2):
                connect(graph, missing + i, missing + i + delta // 2)
    return graph


def check_circles(limit):
    tests = 0
    for h in range(3, limit):
        for q in range(h + 1, limit + 1):
            rows = circle(h, q)
            assert 3 * (min(map(int.bit_count, rows)) + 1) >= 2 * h - 1
            for x, y in combinations(range(q), 2):
                if rows[x] & (1 << y):
                    assert (rows[x] | rows[y]).bit_count() <= h
            tests += 1
    return tests


def check_complements(limit):
    tests = 0
    for delta in range(4, limit, 2):
        for missing in range(3, delta, 2):
            blue = complement(delta, missing)
            q = delta + missing
            assert list(map(int.bit_count, blue)) == [missing - 1] + [missing] * (q - 1)
            red = [((1 << q) - 1) ^ (1 << i) ^ row for i, row in enumerate(blue)]
            assert list(map(int.bit_count, red)) == [delta] + [delta - 1] * (q - 1)
            # Only x can support the larger center. Test the actual union of
            # possible leaves for each neighbor, including the boundary case.
            best = max(
                (red[0] | red[i]).bit_count() for i in range(q) if red[0] & (1 << i)
            )
            for d in range(2, missing + 1):
                expected = (missing - 1) ** 2 >= delta * (missing - d + 1)
                assert (best < delta + d) == expected
                tests += 1
    return tests


def cases():
    result = set()
    for d in range(2, 13):
        for b in range(1, 8):
            for delta in range(d, 4 * d - b + 1):
                q = delta + d + b - 1
                if delta % 2 or not q % 2:
                    continue
                if 3 * (delta - 1) < 2 * (delta + d - 1) - 1:
                    continue
                if q - delta <= delta - 1 and (q - delta - 1) ** 2 < delta * b:
                    result.add((d, delta, q))
    return result


def reference():
    # Work directly in q, Delta and n without using the small disk
    # in (d,b). The upper cutoff exceeds the proved bound.
    result = set()
    for q in range(5, 180, 2):
        for n in range(4, q + 1):
            for delta in range(2, n - 1, 2):
                if delta < n - delta or q >= 5 * (n - delta) or q > 2 * (n - 1):
                    continue
                if 3 * (delta - 1) < 2 * n - 3 or delta - 1 < q // 2:
                    continue
                if (q - 1 - delta) ** 2 < delta * (q - n + 1):
                    result.add((n - delta, delta, q))
    return result


if __name__ == "__main__":
    print("circle graphs", check_circles(90))
    print("near-regular degree and union tests", check_complements(90))
    triples = cases()
    assert triples == reference() and len(triples) == 29
    assert max(q for _, _, q in triples) == 49
    print("residual triples (d, Delta, q)", sorted(triples))
