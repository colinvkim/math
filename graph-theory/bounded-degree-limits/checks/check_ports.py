"""Check counts of labelled extensions and isomorphism types with two ports."""

from functools import cache
from itertools import combinations, permutations, product
from math import comb

from extensions import counts


@cache
def G(a, b, c):
    if not (a or b or c):
        return 1
    d = 3 if c else 2 if b else 1
    r = [a, b, c]
    r[d - 1] -= 1
    return sum(
        comb(r[0], i) * comb(r[1], j) * comb(r[2], k) * G(r[0] - i + j, r[1] - j + k, r[2] - k)
        for i, j, k in product(*(range(min(d, t) + 1) for t in r))
        if i + j + k <= d
    )


def brute(n, d, caps=None):
    caps = (d - 1, d - 1) if caps is None else caps
    limits = [d] * n + list(caps)
    es = [e for e in combinations(range(n + 2), 2) if e[0] < n]
    perms = [u + p for p in permutations((n, n + 1)) for u in permutations(range(n))]
    maps = [[1 << es.index(tuple(sorted((g[i], g[j])))) for i, j in es] for g in perms]
    labelled, fixed, swap = 0, set(), set()
    for bits in range(1 << len(es)):
        chosen = [k for k in range(len(es)) if bits >> k & 1]
        deg = [0] * (n + 2)
        for k in chosen:
            for v in es[k]:
                deg[v] += 1
        if any(t > limits[v] for v, t in enumerate(deg)):
            continue
        labelled += 1
        images = [sum(g[k] for k in chosen) for g in maps]
        fixed.add(min(images[: len(maps) // 2]))
        swap.add(min(images))
    return labelled, len(fixed), len(swap)


P2 = [1] + [0] * 400
for j in range(1, 401):
    for _ in range(1 + (j >= 3)):
        for n in range(j, 401):
            P2[n] += P2[n - j]


def two(n):
    y = sum(P2[:n])
    yy = sum((j - 1) * P2[n - j] for j in range(2, n + 1))
    y2 = sum(P2[n - j] for j in range(2, n + 1, 2))
    return P2[n] + 3 * y + yy, P2[n] + 2 * y + (yy + y2) // 2


def three(n):
    return G(0, 2, n) - G(2, 0, n) + G(0, 0, n)


def split_ports():
    swaps = list(permutations((0, 1)))
    for d, caps in [(1, (1, 1)), (2, (1, 1)), (2, (1, 2)), (2, (2, 2))]:
        fixed = counts(4, d, caps)
        free = counts(4, d, caps, swaps) if caps[0] == caps[1] else None
        for n in range(5):
            _, direct, permuted = brute(n, d, caps)
            if fixed[n] != direct or (free is not None and free[n] != permuted):
                raise ArithmeticError((n, d, caps, fixed, free, direct, permuted))
        print("General port formula", d, caps, fixed, free)
    if counts(5, 0) != [1] * 6 or counts(10, 2) != P2[:11]:
        raise ArithmeticError("No-port comparison")


def main():
    split_ports()
    expected3 = [(1, 1, 1), (4, 4, 3), (32, 20, 14), (341, 74, 46), (4678, 275, 168)]
    for n in range(5):
        for d, expected in [(2, (G(2, n, 0) - G(0, n, 0),) + two(n)), (3, expected3[n])]:
            direct = brute(n, d)
            if direct != expected or (d == 3 and three(n) != direct[0]):
                raise ArithmeticError((n, d, direct, expected))
            print("Two ports", n, d, direct)
    for n in (25, 100, 400):
        print("Order", n, "port-free", P2[n], "two unit caps", two(n))
    for n in (12, 24, 48, 96):
        print("Labelled subcubic", n, G(0, 0, n), three(n))


if __name__ == "__main__":
    main()
