"""Reproduce the Higman–Sims graph, signed witnesses and case lists of §6."""

from itertools import combinations
from math import comb


def require(ok, message):
    if not ok:
        raise ValueError(message)


def octads():
    generator = sum(1 << i for i in [11, 9, 7, 6, 5, 1, 0])
    for message in range(1 << 12):
        code = 0
        for i in range(12):
            if message >> i & 1:
                code ^= generator << i
        code |= (code.bit_count() % 2) << 23
        if code.bit_count() == 8:
            yield code


def graph():
    blocks = [mask % (1 << 22) for mask in octads() if mask >> 22 == 3]
    require(len(blocks) == len(set(blocks)) == 77, "block count")
    require(all(b.bit_count() == 6 for b in blocks), "block size")
    for triple in combinations(range(22), 3):
        t = sum(1 << j for j in triple)
        require(sum(b & t == t for b in blocks) == 1, "Steiner property")

    adj = [set() for _ in range(100)]

    def join(i, j):
        adj[i].add(j)
        adj[j].add(i)

    for i in range(22):
        join(0, i + 1)
        for j, b in enumerate(blocks, 23):
            if b >> i & 1:
                join(i + 1, j)
    for i, j in combinations(range(77), 2):
        if not blocks[i] & blocks[j]:
            join(i + 23, j + 23)
    for i, row in enumerate(adj):
        require(len(row) == 22 and i not in row, "degree")
        for j in range(i):
            require((j in row) == (i in adj[j]), "symmetry")
            require(len(adj[j] & row) == (0 if j in row else 6), "common count")
    return adj


TABLE = [0, 56, 68, 80, 48, 82, 72, 84, 52, 64, 32, 66, 56, 68, 36, 48, 16, 72, 40, 52, 20, 54]
N = range(100)


def generators(adj):
    # fmt: off
    x = [int(i in [2,3,4,5,6,8,9,10,11,14,15,16,20,22,26,27,28,29,32,33,34,37,38,45,47,50,52,58,59,60,61,63,65,68,69,70,71,76,77,78,79,81,83,85,86,92,93,94,95,97,98,99]) for i in N]
    x[12] = -3
    x[35] = x[80] = -1
    yield 11, x
    yield 1, [int(i in (0, 1)) for i in N]
    yield 16, [1 - (i in adj[0]) - 6*(i == 0) for i in N]
    for r,D in [
        (15, [0,1,2,3,4,5,6,7,8,11,18,22,23,27,29,33,35,36,41,47,49,51,57,58,62,65,67,76,84,85,88,89,92,94]),
        (19, [0,17,18,23,24,46,67,80,12,13,19,21,43,44,75,88]),
        (20, [0,1,2,3,4,31,47,51,58,84]),
        (21, [0, 23, *sorted(adj[0] & adj[23])[:5]]),
    ]:
        yield r, [int(i not in D) for i in N]
    # fmt: on


def witnesses(adj):
    basic = dict(generators(adj))
    for r, x in basic.items():
        require(
            100 * r - 22 * sum(x) == TABLE[r] and max(sum(x[j] for j in row) for row in adj) <= r,
            f"generator {r}",
        )
    # Record multiplicity of cap 16 first, followed by other generators.
    # fmt: off
    patterns = [
        (0,), (0,1), (3,20), (2,15), (3,), (1,11), (2,20,20), (1,15,20),
        (2,20), (1,15), (2,), (0,11), (1,20,20), (0,15,20), (1,20),
        (0,15), (1,), (0,19,20), (0,20,20), (0,19), (0,20), (0,21),
    ]
    # fmt: on
    sols = {}
    for r, (copies, *extra) in enumerate(patterns):
        quotient, residue = divmod(16 * copies + sum(extra), 22)
        require(residue == r, "generator sum")
        spikes = (9, 10, 14)[:copies]
        sols[r] = [
            sum(basic[u][i] for u in extra)
            - quotient
            + sum(1 - (i in adj[j]) - 6 * (i == j) for j in spikes)
            for i in N
        ]
    return sols


def parity(T, c):
    for P in range(2, T + 1, 4):
        for b in range(P + 1):
            for e in range(P - b + 1):
                for f in range(P - b - e + 1):
                    a = P - b - e - f
                    H = 8 * b + 12 * e + 16 * f
                    F = 64 * b + 144 * e + 256 * f
                    R = 100 - P
                    M = 22 * P - H
                    L = 16 * P + 6 * P * P - 6 * H - F
                    k, rem = divmod(L - 16 * M + 60 * R, 32)
                    j, rem2 = divmod(M - 6 * R - 8 * k, 4)
                    i = R - j - k
                    if rem or rem2 or min(i, j, k) < 0:
                        continue
                    if (
                        20 * i + 120 * j + 364 * k + 56 * b + 220 * e + 560 * f
                        != 2 * comb(P, 3) - (P - 2) * H + F - H
                    ):
                        continue
                    if 16 * (k + b + e + f + j * (c == 6)) + 100 * c <= 28 * T:
                        yield P, (a, b, e, f), (i, j, k)


def check():
    adj = graph()
    sols = witnesses(adj)
    require(set(sols) == set(range(22)), "witness residues")
    candidates = {}
    for r, x in sorted(sols.items()):
        require(TABLE[r] <= TABLE[(r - 16) % 22] + 16, "slack descent")
        require(min(x) >= (-5 if r <= 16 else -1) and len(x) == 100, "signed witness")
        require(all(sum(x[j] for j in row) <= r for row in adj), "degree cap")
        require(100 * r - 22 * sum(x) == TABLE[r], "total")
        for T in range(100 * r % 22, TABLE[r], 22):
            c = (T + 8 * r) % 16
            if 28 * T >= 100 * c:
                candidates.setdefault(c, []).append(T)
    expected = {
        0: [8, 24, 40],
        2: [10, 18, 26, 34, 42, 50, 58],
        4: [28, 44, 60],
        6: [30, 46, 62],
        8: [32],
        10: [50],
    }
    require({c: sorted(v) for c, v in candidates.items()} == expected, "case list")
    for c in (6, 10):
        for T in sorted(candidates[c]):
            rows = []
            if T in {46, 62}:
                rows.append((30, (0, 30, 0, 0), (70, 0, 0)))
            if T == 62:
                rows.append((34, (1, 33, 0, 0), (44, 22, 0)))
            require(list(parity(T, c)) == rows, f"parity at {T}")
    print(
        "Higman-Sims parameters, 22 signed packings, 18 slack cases and four parity tests passed."
    )


if __name__ == "__main__":
    check()
