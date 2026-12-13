"""Check the full deletion profile on disjoint shards of all small trees."""

import argparse
import json
import sys
from collections import Counter
from pathlib import Path

import networkx as nx

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "checks"))
from deletion import encode, states, worst  # noqa: E402


def profile(limit, worker=0, workers=1):
    if not (0 <= worker < workers and 2 <= limit <= 20):
        raise ValueError("Expected a valid shard and limit between 2 and 20")
    counts = Counter()
    maxima = {}
    for n in range(2, limit + 1):
        for i, tree in enumerate(nx.nonisomorphic_trees(n)):
            if i % workers != worker:
                continue
            counts["trees"] += 1
            small, large = sorted(nx.bipartite.sets(tree), key=len)
            a, b = len(small), len(large)
            shape = encode(tree, next(iter(small)))
            for cap in range(1, b + 1):
                counts["tests"] += 1
                restricted = min(states(shape, cap)[:2])
                free = min(states(shape, cap, False)[:2])
                m = worst(a, b, cap)
                if not (0 <= free <= restricted <= m and 2 * restricted <= max(2, m) * free):
                    raise ArithmeticError((shape, a, b, cap, free, restricted, m))
                if restricted > free:
                    counts["gap"] += 1
                row = maxima.setdefault(f"{a},{b},{cap}", [0, 0])
                row[0] = max(row[0], restricted)
                if free <= 2:
                    row[1] = max(row[1], restricted)
    return dict(limit=limit, worker=worker, workers=workers, counts=dict(counts), maxima=maxima)


def combine(rows):
    rows = sorted(rows, key=lambda v: v["worker"])
    limit = rows[0]["limit"]
    totals = Counter()
    data = Counter()
    paired = Counter()
    for index, row in enumerate(rows):
        if row["worker"] != index or row["workers"] != len(rows) or row["limit"] != limit:
            raise ValueError("Incomplete or incompatible shards")
        totals.update(row["counts"])
        for key, (cost, pair) in row["maxima"].items():
            abk = tuple(map(int, key.split(",")))
            data[abk] = max(data[abk], cost)
            paired[abk] = max(paired[abk], pair)
    expected = {
        (a, b, r): worst(a, b, r)
        for a in range(1, limit // 2 + 1)
        for b in range(a, limit + 1 - a)
        for r in range(1, b + 1)
    }
    if dict(data) != expected or dict(paired) != expected:
        raise ArithmeticError("A sharp bound was missed")
    return dict(**totals, triples=len(data))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("limit", type=int)
    parser.add_argument("--worker", type=int, default=0)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    print(json.dumps(profile(args.limit, args.worker, args.workers), sort_keys=True))


if __name__ == "__main__":
    main()
