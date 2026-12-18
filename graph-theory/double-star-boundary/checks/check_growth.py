"""Check the parametric Kneser constructions in §9, using only integers."""

import json
from collections import defaultdict
from itertools import combinations
from pathlib import Path

V = range(21)
LABELS = list(map(frozenset, combinations(range(7), 2)))
FULL = [{j for j in V if e.isdisjoint(LABELS[j])} for e in LABELS]
EXTRA = [set(V) - row - {i} for i, row in enumerate(FULL)]
JOINS = [(i, k) for i, k in combinations(V, 2) if k in EXTRA[i]]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def vector(row, length):
    return type(row) is list and len(row) == length and all(type(x) is int for x in row)


def check(record):
    require(type(record) is list and len(record) == 8, "record")
    g, j, order, start, y, z, base, slope = record
    require(vector(record[:4], 4) and start in (0, 1), "parameters")
    ray = slope is not None
    require(ray or not start, "singletons must be t = 0")
    require(g in range(10) and j in range(g % 2, 46, 2), "residue")
    gap = 483 * g - 105 * j - 230 * order
    require(0 <= gap <= 414, "distance from linear bound")
    shift, u = divmod(order, 21)
    cap = g - 10 * shift
    require(vector(y, 21) and set(y) <= {0, 1} and sum(y) == u, "class sizes")
    require(vector(z, 105) and min(z) >= -start and max(z) <= 3, "join degrees")
    target = u + (j - 3 * cap) // 2
    require(target <= 43, "same-class bound")
    typical = [{} for _ in V]
    for (i, k), a in zip(JOINS, z, strict=True):
        typical[i][k] = typical[k][i] = a
    profiles = [[p] for p in typical]
    for factor, moves in [(0, base), (1, slope)]:
        if moves is None and factor == 1:
            continue
        require(type(moves) is list, "moves")
        change = defaultdict(int)
        used = [0] * 21
        for action in moves:
            require(vector(action, 4), "action")
            i, drop, add, count = action
            require(i in V and drop != add and count > 0, "action data")
            used[i] += count
            p = typical[i].copy()
            for k, sign in [(drop, -1), (add, 1)]:
                if k != -1:
                    require(k in EXTRA[i], "move outside join")
                    p[k] += sign
                    change[i, k] += count * sign
            profiles[i].append(p)
        require(max(used) <= 14 * (1 if factor else 1 + start), "vertices needed per class")
        for i, k in JOINS:
            coeff = 1 if factor else start + typical[i][k]
            require(
                (y[i] - y[k]) * coeff + change[i, k] == change[k, i],
                f"join balance {i}, {k}, coefficient {factor}",
            )
    for i in V:
        require(len(FULL[i]) == len(EXTRA[i]) == 10, "degree coefficients")
        for p in profiles[i]:
            require(min(p.values()) >= -start, "negative degree")
            require(sum(y[r] for r in FULL[i]) + sum(p.values()) <= cap, "degree cap")
    for i, k in JOINS:
        common = FULL[i] & FULL[k]
        require(len(common) == 6, "double mandatory coefficient")
        value = sum(y[r] for r in common)
        for a, b in [(i, k), (k, i)]:
            slots = EXTRA[a] & FULL[b]
            require(len(slots) == 4, "single mandatory coefficient")
            value += min(sum(p[r] for r in slots) for p in profiles[a])
        require(value >= target, f"common count at {i}, {k}")
    return (g, j), (start, ray), gap


def main():
    coverage = defaultdict(list)
    attained = [0, 0]
    gaps = []
    data = json.loads(Path(__file__).with_name("growth.json").read_text())
    for record in data:
        key, interval, gap = check(record)
        coverage[key].append(interval)
        gaps.append(gap)
        if gap < 230:
            start, ray = interval
            attained[0] += start == 0
            attained[1] += ray
    for g in range(10):
        for j in range(g % 2, 46, 2):
            require(
                sorted(coverage[g, j]) in ([(0, True)], [(0, False), (1, True)]),
                f"coverage at {g}, {j}",
            )
    print("Attained the floor at t=0, t>=1", attained)
    print(len(data), "records for", len(coverage), "pairs, maximum gap numerator", max(gaps))


if __name__ == "__main__":
    main()
