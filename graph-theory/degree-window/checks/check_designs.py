"""Construct small instances of the covers and both near-full degree witnesses."""

from itertools import combinations, product


def require(condition, data):
    if not condition:
        raise AssertionError(data)


def affine(p, z):
    large = z * p**3 + p + 1
    # Check pairs after quotienting equal labels; each label really occurs.
    labels = list(product(range(p), repeat=2))
    size = dict.fromkeys(labels, 0)
    for i in range(large - 1):
        size[labels[i % len(labels)]] += 1
    points = {key: set() for key in labels}
    blocks = []
    for i in range(p + 1):
        for j in range(p):
            line = [(x, y) for x, y in labels if (x if i == p else y - i * x) % p == j]
            require(len(line) == p, (i, j))
            for _ in range(z):
                for xy in line:
                    points[xy].add(len(blocks))
                blocks.append(sum(size[xy] for xy in line))
    require(min(size.values()) >= 2, p)
    require(all(len(r) == z * (p + 1) for r in points.values()), (p, z))
    require(all(len(points[u] & points[v]) == z for u, v in combinations(labels, 2)), (p, z))
    a, b, q = z * p * (p + 1), max(max(blocks), z * (p + 1)), z - 1
    require(len(blocks) == a <= large + q, p)
    k = large // 2
    x = 2 * b + a + q + 1
    w = k - x
    require(1 <= x <= k, (p, z, large, x))
    require(large + q + w + 2 * b + a < large + k, (p, z))
    # One step less no longer follows from the counting certificate.
    require(large + q + w + 1 + 2 * b + a == large + k, (p, z))
    return len(labels) * (len(labels) + 1) // 2


def square(m, missing, z):
    k = m * m
    large = k * k
    small_side, big_side = large - 1 + z // 2, large - 1 + (z + 1) // 2
    degree = missing + (z + 1) // 2
    # Count in-cuts by inverting the cyclic offsets.
    counts = [sum((j - i) % big_side < small_side for i in range(degree)) for j in range(big_side)]
    require(big_side - degree < large - missing, (m, z))
    require(small_side - min(counts) < large - missing, (m, z))
    require(sum(counts) == small_side * degree, (m, z))
    # Try each possible split of the non-leaf roots, with the largest first.
    children = [m - 1] + [m] * (m - 1)
    for n_away in range(degree + 1):
        moved = sum(sorted(children, reverse=True)[:n_away])
        rest = sum(min(degree, c) for c in sorted(children, reverse=True)[n_away:])
        require(big_side + degree + missing + moved + rest < large + k, (m, z, n_away))


def clique(k, large, a, missing, z):
    small_side, big_side = large - missing - 1, large + missing + z - 1
    adj = [set() for _ in range(small_side)]
    for i in range(a):
        for j in range(a):
            adj[(a * i + j) % small_side].add(i)
    require(sum(map(len, adj)) == a * a, (k, z))
    cap = large - missing
    require(big_side - min(map(len, adj)) < cap, (k, z))
    require(max(small_side, small_side - a + a - 1) < cap, (k, z))
    # Three possible center types. Remove its neighbors already using the cover.
    for degree, spare in [(a, 0), (0, a), *((d, a - d) for d in set(map(len, adj)))]:
        require(big_side + 2 * degree + spare + missing < large + k, (k, z, degree, spare))


if __name__ == "__main__":
    total = sum(affine(p, z) for p in (7, 11, 13, 17) for z in (1, 2, 3, 7))
    for n in (8, 12, 17):
        for w in (0, 1, 2):
            for z in (2, 3):
                square(n, w, z)
    for w in (0, 1, 2):
        for z in (1, 3, 5):
            clique(1200, 25_000, 560, w, z)
    print(f"16 affine designs, {total} unordered label pairs with repeats")
    print("18 square-root cuts and 9 cuts with a red clique passed.")
