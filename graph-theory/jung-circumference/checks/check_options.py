"""Finite stress tests for simultaneous gap choices and Lemma 8.

A contact is a dictionary from projection vertex to its nonnegative weight.
All occurrences of one vertex with positive weight have the same value.
The tests enumerate options directly, independent of the run calculation.
"""

from collections import Counter
from itertools import combinations, product


def require(condition, *data):
    if not condition:
        raise ValueError(data)


def pairs(left, right):
    return [
        (x, y)
        for u, x in left.items()
        for v, y in right.items()
        if u != v
    ]


def levels(options):
    """Compare the lexicographic choice with independent levelwise maxima."""
    if not options:
        return None
    chosen = max(tuple(sorted(pair, reverse=True)) for pair in options)
    top = max(max(pair) for pair in options)
    for j in range(1, top + 1):
        best = max((x >= j) + (y >= j) for x, y in options)
        require((chosen[0] >= j) + (chosen[1] >= j) == best, options, chosen, j)
    return chosen


def joint_check():
    lists = [
        {i: i + 1 if code == 2 else 0 for i, code in enumerate(row) if code}
        for row in product(range(3), repeat=4)
        if any(row)
    ]
    strong = 0
    for left, right in product(lists, repeat=2):
        strong += levels(pairs(left, right)) is not None
    # Without consistency at a shared vertex, its weights can be 4 and 2.
    # No choice attains both the two contributions at 2 and the one at 4.
    relaxed = pairs({0: 4, 1: 2}, {0: 2, 2: 0})
    require((2, 2) in relaxed and (4, 0) in relaxed, relaxed)
    require(all(max(a, b) < 4 or min(a, b) < 2 for a, b in relaxed), relaxed)
    return len(lists) ** 2, strong


def can_choose(contacts, k):
    """Maximum bipartite matching by alternating paths."""
    matching = {}

    def augment(i, seen):
        for w in contacts[i]:
            if w in seen:
                continue
            seen.add(w)
            if w not in matching or augment(matching[w], seen):
                matching[w] = i
                return True
        return False

    for i in range(len(contacts)):
        if augment(i, set()) and len(matching) == k:
            return True
    return False


def audit(contacts, high, k, counts):
    original = len(contacts)
    e = original - k
    require(can_choose(contacts, k), contacts)

    def blocker(row):
        return len(row) == 1 and next(iter(row)) in high and not any(row.values())

    kept = list(contacts)
    for row in contacts:
        if blocker(row):
            sub = kept.copy()
            sub.remove(row)
            if can_choose(sub, k):
                kept = sub
    require(sum(map(blocker, kept)) <= 1, kept)
    counts["removed blockers"] += original - len(kept)
    counts["surviving blockers"] += any(map(blocker, kept))

    chosen = [levels(pairs(kept[i - 1], row)) for i, row in enumerate(kept)]
    strong = [pair for pair in chosen if pair is not None]
    require(len(strong) >= k, kept)
    top = max(high.values())
    m = {j: sum(value >= j for value in high.values()) for j in range(1, top + 1)}
    f = {j: sum(v >= j for pair in strong for v in pair) for j in m}
    r = max(j for j in m if j <= m[j])
    p = max(k, top + 3)
    for j in m:
        if j > r:
            ok = f[j] * (p - 2) >= k * min(p - 2, m[j])
        elif r >= 2:
            ok = r * f[j] + 2 * e >= r * k
        else:
            ok = 3 * f[1] + 2 * e >= k
        require(ok, kept, j, m, f, r, k, e, p)
        counts["levels checked"] += 1
    total = (p - 2) * (2 * e + 2 * f[1] + sum(f.values()))
    target = k * (r * (p - 2) + sum(min(m[j], p - 2) for j in m if j > r))
    require(total >= target, kept, total, target)
    counts["lists checked"] += 1
    counts["equalities"] += total == target
    counts["correction needed"] += total - 2 * f[1] * (p - 2) < target
    return f


def main():
    print("Pairs checked and strong pairs:", joint_check())
    counts = Counter()
    for k in range(3, 6):
        for a in range(k, k + 3):
            choices = list(combinations(range(a), k - 1))
            for vertices in [(0,)] + [(0, v) for v in range(1, k)]:
                for values in product(range(1, 4), repeat=len(vertices)):
                    high = dict(zip(vertices, values))
                    for occurrences in product(choices, repeat=len(vertices)):
                        contacts = [{i: 0} for i in range(k)] + [{k: 0} for _ in range(a - k)]
                        for w, places in zip(vertices, occurrences):
                            for i in places:
                                contacts[i][w] = high[w]
                        audit(contacts, high, k, counts)
    # At k=3 a single remaining blocker can reduce F to one.
    sharp = audit([{0: 0}, {0: 1, 1: 0}, {0: 1, 2: 0}], {0: 1}, 3, counts)
    require(sharp == {1: 1}, sharp)
    # The auxiliary estimate F >= 2m-1 needs A<k-1. Here A=2, k=3, m=3.
    many = {0: 1, 1: 1, 2: 1}
    f = audit([many, many, {3: 0}], many, 3, counts)
    require(f[1] == 4 < 2 * len(many) - 1, f)
    print("Option lists and thresholds:", dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
