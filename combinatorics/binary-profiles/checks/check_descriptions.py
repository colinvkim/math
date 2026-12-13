"""Stress the small-cell decomposition against a direct bijection test.

A description records ordered sorts and a background matrix. Ordinary
exceptions in each example are supported on blocks of size at most B.
No sort names or block boundaries are required to agree under a bijection.
"""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, permutations
from random import Random

REV = (0, 1, 3, 2)
B = 3


@dataclass
class Description:
    sorts: list
    ordered: set
    background: dict
    actual: list


def build(sorts, ordered, direction, exceptions):
    # Sort numbers increase through the global order in these examples.
    n = len(sorts)
    background = {}
    for s in set(sorts):
        for t in set(sorts):
            if s in ordered and t in ordered and s != t:
                background[s, t] = 2 if s < t else 3
            elif s in ordered and s == t:
                background[s, t] = direction[s]
            elif (s in ordered) != (t in ordered):
                background[s, t] = 1
            else:
                background[s, t] = 0
    actual = [[None] * n for _ in sorts]
    for x, y in combinations(range(n), 2):
        c = exceptions.get((x, y), background[sorts[x], sorts[y]])
        actual[x][y], actual[y][x] = c, REV[c]
    return Description(sorts, ordered, background, actual)


def direct(left, right, f):
    return all(
        left.actual[x][y] == right.actual[f[x]][f[y]] for x, y in combinations(range(len(f)), 2)
    )


def components(vertices, desc):
    unseen = set(vertices)
    parts = set()
    while unseen:
        reached = {unseen.pop()}
        stack = list(reached)
        while stack:
            x = stack.pop()
            new = {
                y
                for y in unseen
                if desc.actual[x][y] != desc.background[desc.sorts[x], desc.sorts[y]]
            }
            unseen -= new
            reached |= new
            stack.extend(new)
        if len(reached) > B:
            raise ValueError("Invalid test, deviation component exceeds block bound")
        parts.add(frozenset(reached))
    return parts


def split(desc, points, marks):
    return {
        x: (desc.sorts[x], sum(z < x and desc.sorts[z] == desc.sorts[x] for z in marks))
        for x in points
    }


def decomposition(left, right, f):
    """Test a proposed matching by the checks from QUASI.md."""
    cells = [(s, right.sorts[f[x]]) for x, s in enumerate(left.sorts)]
    counts = Counter(cells)
    marks = {x for x, key in enumerate(cells) if counts[key] <= 2 * B}
    ordinary, ordered = [], []
    for x, (s, t) in enumerate(cells):
        if any(left.actual[x][z] != right.actual[f[x]][f[z]] for z in marks):
            return False
        if x not in marks:
            if (s in left.ordered) != (t in right.ordered):
                return False
            (ordered if s in left.ordered else ordinary).append(x)

    # The large cells with an ordinary endpoint must agree on backgrounds.
    for x in ordinary:
        s, t = cells[x]
        for y in ordinary + ordered:
            u, v = cells[y]
            if left.background[s, u] != right.background[t, v]:
                return False
    parts = components(ordinary, left)
    images = {frozenset(f[x] for x in group) for group in parts}
    if images != components([f[x] for x in ordinary], right):
        return False
    for group in parts:
        if any(left.actual[x][y] != right.actual[f[x]][f[y]] for x, y in combinations(group, 2)):
            return False

    li = split(left, ordered, marks)
    ri = split(right, [f[x] for x in ordered], {f[z] for z in marks})
    subcells = defaultdict(list)
    for x in ordered:
        subcells[li[x], ri[f[x]]].append(x)
    for (source, target), xs in subcells.items():
        ys = [f[x] for x in xs]
        for side in (xs, ys):
            if max(side) - min(side) + 1 != len(side):
                return False
        if len(xs) >= 2:
            s, t = source[0], target[0]
            a, b = left.background[s, s], right.background[t, t]
            if a != b and a != REV[b]:
                return False
            if ys != sorted(ys, reverse=(a != b)):
                return False
    # Between separated intervals, comparing one representative is enough.
    for g, h in combinations(subcells.values(), 2):
        x, y = g[0], h[0]
        if left.actual[x][y] != right.actual[f[x]][f[y]]:
            return False
    return True


def run():
    yes = no = 0

    def test(a, b, f):
        nonlocal yes, no
        expected = direct(a, b, f)
        if expected != decomposition(a, b, f):
            raise ValueError(("decomposition mismatch", f, expected))
        if expected:
            yes += 1
        else:
            no += 1

    # All permutations of two copies of a chain with opposite conventions.
    a = build([0] * 8, {0}, {0: 2}, {})
    b = build([1] * 8, {1}, {1: 3}, {})
    for f in permutations(range(8)):
        test(a, b, f)
    # One chain split into two large cells and a singleton. The ordinary
    # part consists of paths, and the first middle vertex gets its own
    # target sort. Removing that mark breaks the first component in two.
    start = 19
    edges = {(i + j, i + j + 1): 2 for i in range(start, start + 48, 3) for j in (0, 1)}
    a = build([0] * 19 + [1] * 48, {0}, {0: 2}, edges)
    b = build(
        [0] * 9 + [1] + [2] * 9 + [3, 4] + [3] * 22 + [5] * 24, {0, 1, 2}, {0: 2, 1: 2, 2: 2}, edges
    )
    rng = Random(734)
    for _ in range(80):
        bases = list(range(start, start + 48, 3))
        rng.shuffle(bases)
        f = [*range(start), *(x + j for x in bases for j in range(3))]
        test(a, b, f)
        for i, j in ((2, 4), (10, 11), (0, 35), (27, 33), (43, 45)):
            g = f.copy()
            g[i], g[j] = g[j], g[i]
            test(a, b, g)
    # A whole two-vertex chain can also be one ordinary exceptional block.
    a = build([0, 0], {0}, {0: 2}, {})
    b = build([0, 0], set(), {}, {(0, 1): 2})
    for f in permutations(range(2)):
        test(a, b, f)
    if yes != 82:
        raise ValueError(("unexpected number of actual isomorphisms", yes))
    print("description matches and mismatches", yes, no)


if __name__ == "__main__":
    run()
