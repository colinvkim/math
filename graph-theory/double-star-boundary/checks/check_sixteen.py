"""Finite obstruction to b = -1 at D = 16, using integer comparisons."""

from collections import Counter
from itertools import combinations, combinations_with_replacement

POINTS = range(7)
EDGES = tuple(combinations(POINTS, 2))
TRIPLES = tuple(combinations(POINTS, 3))
MEET = {e: tuple(f for f in EDGES if e != f and set(e) & set(f)) for e in EDGES}


def tables(u):
    """Place multiplicities in lexicographic order with specified row sums."""
    left = [4 * x for x in u]
    cap = {(i, j): u[i] + u[j] + min(u[t] for t in POINTS if t not in (i, j)) - 1 for i, j in EDGES}
    ell = {}

    def extend(p):
        if p == len(EDGES):
            if not any(left):
                yield ell.copy()
            return
        i, j = EDGES[p]
        upper = min(left[i], left[j], cap[i, j])
        # Finish all triples {z,i,j} with z<i. Require 3 h(T) <= ell(T).
        for z in range(i):
            limit = 3 * (u[z] + u[i] + u[j] - 1) // 2
            upper = min(upper, limit - ell[z, i] - ell[z, j])
        for m in range(left[i] if j == 6 else 0, upper + 1):
            ell[i, j] = m
            left[i] -= m
            left[j] -= m
            yield from extend(p + 1)
            left[i] += m
            left[j] += m

    yield from extend(0)


def demands(u, ell):
    for T in TRIPLES:
        labels = tuple(combinations(T, 2))
        h = sum(ell[e] for e in labels) - sum(u[i] for i in T) + 1
        if h > 0:
            for e, f in combinations(labels, 2):
                yield e, f, h


def survives(domains, ell):
    """Require reciprocal references, then check the incoming capacity."""
    seen = {e: {f for X in domains[e] for f in X} for e in EDGES}
    final = {e: [X for X in domains[e] if all(e in seen[f] for f in X)] for e in EDGES}
    if not all(final.values()):
        return False
    return all(sum(min(X.count(f) for X in final[e]) for e in MEET[f]) <= ell[f] for f in EDGES)


def test(u, ell):
    initial = {}
    credit = {}
    for e in EDGES:
        targets = [f for f in MEET[e] if ell[f]]
        initial[e] = [
            X for m in range(ell[e] + 1) for X in combinations_with_replacement(targets, m)
        ]
        for X in initial[e]:
            for f in MEET[e]:
                credit[X, f] = sum(set(f).isdisjoint(t) for t in X)

    bills = list(demands(u, ell))
    passed = 0

    def visit(p, rows):
        nonlocal passed
        if p == len(bills):
            passed += 1
            if survives(rows, ell):
                raise ValueError(f"survivor {u} {ell}")
            return
        e, f, h = bills[p]
        for t in range(h + 1):
            a = [X for X in rows[e] if credit[X, f] >= t]
            b = [Y for Y in rows[f] if credit[Y, e] >= h - t]
            if a and b:
                visit(p + 1, {**rows, e: a, f: b})

    visit(0, initial)
    return passed


if __name__ == "__main__":
    counts = Counter()
    total = 0
    for u in combinations_with_replacement(range(5), 7):
        if sum(u) != 8:
            continue
        for ell in tables(u):
            if any(sum(ell[e] for e in EDGES if i in e) != 4 * u[i] for i in POINTS):
                raise ValueError("incorrect multigraph")
            total += test(u, ell)
            counts[u] += 1
    print("tables", sorted(counts.items()), "splits reaching the final test", total)
    if (
        counts
        != {
            (0, 1, 1, 1, 1, 1, 3): 125,
            (0, 1, 1, 1, 1, 2, 2): 193,
            (1, 1, 1, 1, 1, 1, 2): 4245,
        }
        or total != 161652
    ):
        raise ValueError("incomplete census")
