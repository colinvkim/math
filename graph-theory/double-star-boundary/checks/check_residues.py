"""Small integer constructions for the Kneser packing and common-neighbor tests."""

from itertools import combinations

PAIRS = tuple(combinations(range(7), 2))
TRIPLES = tuple(combinations(range(7), 3))


def cycle(*vertices):
    return [
        tuple(sorted((a, b))) for a, b in zip(vertices, vertices[1:] + vertices[:1], strict=True)
    ]


def examples():
    # g, loss, twice the largest triple deficit, multiset of slack edges
    yield 0, 0, 0, []
    yield 1, 1, -1, [(0, 1)] + [(x, y) for x in (0, 1) for y in range(2, 7)]
    yield 2, 1, 0, [e for e in combinations(range(6), 2) if e not in [(0, 1), (2, 3), (4, 5)]]
    yield (
        3,
        1,
        1,
        [(0, 1)]
        + 2 * [(0, 2), (1, 2)]
        + [(x, y) for y, omit in enumerate((0, 1, 2, 2), 3) for x in range(3) if x != omit],
    )
    yield 4, 0, 4, [(0, 1)] * 4
    yield 4, 1, 0, [e for e in PAIRS if e not in cycle(*range(7))]
    yield (
        5,
        1,
        1,
        list(combinations(range(4), 2))
        + [(0, 1), (1, 2), (2, 3)]
        + [(0, 4), (1, 4), (0, 5), (3, 5), (2, 6), (3, 6)],
    )
    yield 6, 0, 6, 2 * [(0, 1), (0, 2), (1, 2)]
    yield (
        6,
        1,
        0,
        [(0, i) for i in range(1, 7)]
        + [(0, 1), (0, 4)]
        + cycle(1, 2, 3, 4, 5, 6)
        + [(2, 5), (3, 6)],
    )
    yield 7, 0, 1, cycle(*range(7))
    yield 8, 0, 2, list(combinations(range(4), 2)) + [(0, 1), (2, 3)]
    yield (
        8,
        1,
        0,
        [(0, 1)] * 3 + [(x, y) for x in (0, 1) for y in range(2, 7)] + cycle(2, 3, 4, 5, 6),
    )
    yield 9, 0, 1, [(0, i) for i in range(1, 7)] + [(1, 2), (3, 4), (5, 6)]


def check(ok, why):
    if not ok:
        raise ValueError(why)


def verify(g, loss, budget, edges):
    check(all(e in PAIRS for e in edges), "invalid slack")
    check(len(edges) == g + 10 * loss, "total slack")
    sums = [sum(x in e for e in edges) for x in range(7)]
    check(all(v % 4 == 2 * (g % 2) for v in sums), "residue")
    q = [v // 2 for v in sums]
    sizes = {e: -loss + (q[e[0]] + q[e[1]]) // 2 - edges.count(e) for e in PAIRS}
    check(sum(sizes.values()) == 2 * g - loss, "order")
    # Substitute n=10a+g, class sizes a+sizes[e]. Verify all constant terms.
    for e in PAIRS:
        neighbors = [f for f in PAIRS if not set(e).intersection(f)]
        check(len(neighbors) == 10, "degree slope")
        check(sum(sizes[f] for f in neighbors) == g - edges.count(e), "degree")
    worst = max(2 * sum(set(e) <= set(T) for e in edges) - sum(q[i] for i in T) for T in TRIPLES)
    check(worst == budget, "triple budget")
    for a, b in combinations(PAIRS, 2):
        if not set(a).intersection(b):
            continue
        common = [f for f in PAIRS if not (set(a) | set(b)).intersection(f)]
        check(len(common) == 6, "codegree slope")
        check(2 * sum(sizes[f] for f in common) >= g - 2 * loss - budget, "codegree")
    print(g, loss, budget, q, worst, min(sizes.values()))


if __name__ == "__main__":
    rows = list(examples())
    check(
        sorted((g, loss, budget) for g, loss, budget, _ in rows)
        == [
            (0, 0, 0),
            (1, 1, -1),
            (2, 1, 0),
            (3, 1, 1),
            (4, 0, 4),
            (4, 1, 0),
            (5, 1, 1),
            (6, 0, 6),
            (6, 1, 0),
            (7, 0, 1),
            (8, 0, 2),
            (8, 1, 0),
            (9, 0, 1),
        ],
        "coverage",
    )
    for row in rows:
        verify(*row)
