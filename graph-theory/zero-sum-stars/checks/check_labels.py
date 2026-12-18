"""Small direct checks of the zero-sum construction and the two placement intervals."""

from itertools import combinations_with_replacement, permutations
from random import Random


def require(condition, state):
    if not condition:
        raise ValueError(state)


def possible(counts, edges, a, b):
    """All residues, using each position at most once. Types are exact twins."""
    modulus = a + b
    mask = 2**modulus - 1
    labels = range(len(counts))

    def rotate(bits, t):
        t %= modulus
        return ((bits << t) | (bits >> (modulus - t))) & mask

    def take(t, j):
        return t[:j] + (t[j] - 1,) + t[j + 1 :]

    ans = 0
    for v in labels:
        states = {take(counts, v): 1}
        for _ in range(b):
            new = {}
            for left, bits in states.items():
                for i in labels:
                    if not left[i]:
                        continue
                    t = take(left, i)
                    partial = rotate(bits, edges[v][i])
                    for j in labels:
                        if t[j]:
                            rem = take(t, j)
                            new[rem] = new.get(rem, 0) | rotate(partial, edges[i][j])
            states = new
        # Conditional on the remaining counts by spoke label, the whole set
        # of short-arm choices is independent of the terminal placement.
        merged = {}
        for left, bits in states.items():
            key = [0] * modulus
            for j, size in enumerate(left):
                key[edges[v][j] % modulus] += size
            key = tuple(key)
            merged[key] = merged.get(key, 0) | bits
        for key, bits in merged.items():
            used = [bits] + [0] * (a - b)
            for j, size in enumerate(key):
                for _ in range(min(size, a - b)):
                    for u in range(a - b, 0, -1):
                        used[u] |= rotate(used[u - 1], j)
            ans |= used[-1]
    return {t for t in range(modulus) if ans >> t & 1}


def brute(counts, labels, a, b):
    types = [i for i, n in enumerate(counts) for _ in range(n)]
    sums = set()
    for v, *tail in permutations(types, 1 + a + b):
        t = sum(labels[v][i] for i in tail[:a])
        t += sum(labels[tail[i]][tail[a + i]] for i in range(b))
        sums.add(t % (a + b))
    return sums


def small_reference():
    rng = Random(81793)
    for j in range(90):
        a, b = [(3, 1), (3, 2), (4, 1), (4, 2), (3, 3)][j % 5]
        counts = [(1, 2, 4), (2, 2, 2, 1), (1,) * 7][j % 3]
        labels = [[0] * len(counts) for _ in counts]
        for x, y in combinations_with_replacement(range(len(counts)), 2):
            labels[x][y] = labels[y][x] = rng.randrange(a + b)
        require(possible(counts, labels, a, b) == brute(counts, labels, a, b), j)
    return 90


def construction(a, b, s):
    length = 2 * (a - 1)
    touched = [set(range(i * (a + b - 1), (i + 1) * (a + b - 1))) for i in range(s)]
    touched = [{x % length for x in t} for t in touched]
    types = {}
    for v in range(length):
        key = (v // (a - 1), *(int(v in t) for t in touched))
        types[key] = 1 + types.get(key, 0)
    counts = tuple(types.values()) + (1,) * s
    labels = [[1] * len(counts) for _ in counts]
    for i, x in enumerate(types):
        for j, y in enumerate(types):
            labels[i][j] = -int(x[0] != y[0])
        for k, t in enumerate(x[1:], len(types)):
            labels[i][k] = labels[k][i] = t
    return 0 not in possible(counts, labels, a, b)


def check_constructions():
    cases = 0
    for b in range(1, 13):
        for a in [b + 2, b + 3, 2 * b + 3]:
            for s in range(1, 3):
                if b >= 10 and a == 2 * b + 3 and s == 2:
                    continue
                expected = 4 * s + 2 * (-(-((a + b - 1) * s) // (2 * (a - 1)))) <= b + 1
                require(construction(a, b, s) == expected, (a, b, s, expected))
                cases += 1
    # Compare the first possible saving at s=3, including an invalid assignment.
    for b, s, a in [(15, 3, 46), (14, 3, 43), (16, 3, 49)]:
        expected = 4 * s + 2 * (-(-((a + b - 1) * s) // (2 * (a - 1)))) <= b + 1
        require(construction(a, b, s) == expected, (a, b, s, expected))
        cases += 1
    return cases


def intervals():
    arms = counts = 0
    for b in range(1, 31):
        for a in range(b + 2, 2 * b + 5):
            # Direct new leaf. Track (number in Q, crossing count) on old arms.
            pairs = {(0, 0)}
            for j in range(a - 1):
                choices = [(0, 0), (1, 1)] if j >= b else [(0, 0), (1, 1), (1, 2), (2, 1)]
                pairs = {(q + c, r + d) for q, r in pairs for c, d in choices if q + c < a}
            attainable = {r for q, r in pairs if b + 1 <= q < a}
            require(attainable == set(range((b + 2) // 2, a + b)), (a, b, attainable))
            arms += 1
            for u in range(1, 1 + a // 2):
                v = a - u
                # Pick roots before endpoints. Try all crossing counts in both directions.
                found = set()
                for pq in range(min(b, u - 1) + 1):
                    for qp in range(min(b - pq, v - 1) + 1):
                        left = min(u - pq, v - 1 - qp) + min(v - qp, u - 1 - pq)
                        if left >= b - pq - qp:
                            found.add(pq + qp)
                require(found == set(range(max(0, b - 2 * u + 1), b + 1)), (a, b, u, found))
                counts += 1
    return arms, counts


if __name__ == "__main__":
    print("Residue sets checked by permutations", small_reference())
    print("Labels on complete graphs checked by all arm placements", check_constructions())
    print("Direct-leaf and center intervals", intervals())
