"""Test all four root states directly by enumerating vertex sets."""

import sys
from collections import Counter
from pathlib import Path

import networkx as nx
from deletion import degree, encode, parts, states, universal_degree, worst

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments"))
from tree_profiles import combine, profile  # noqa: E402


def require(ok, *what):
    if not ok:
        raise ArithmeticError(what)


def brute(tree, root):
    vertices = list(tree)
    masks = [sum(1 << vertices.index(j) for j in tree[i]) for i in vertices]
    r = vertices.index(root)
    n = len(vertices)
    edges = [(vertices.index(i), vertices.index(j)) for i, j in tree.edges]
    best = {}
    for removed in range(1 << n):
        kept = removed ^ ((1 << n) - 1)
        deg = [(adj & kept).bit_count() if kept >> i & 1 else 0 for i, adj in enumerate(masks)]
        # In a forest an edge with both ends of degree at least two is equivalent to a P4.
        if any(min(deg[i], deg[j]) >= 2 for i, j in edges):
            continue
        independent = not any(removed >> i & removed >> j & 1 for i, j in edges)
        for strict in (False, True) if independent else (False,):
            choices = [0] if removed >> r & 1 else [1]
            needed = max(1, max(deg))
            if kept >> r & 1 and not deg[r]:
                choices.append(2)
            if kept >> r & 1 and not any(deg[j] >= 2 and masks[r] >> j & 1 for j in range(n)):
                choices.append(3)
            for i in choices:
                need = max(needed, deg[r] + 1) if i == 3 else needed
                key = (strict, i, need)
                best[key] = min(best.get(key, n + 1), removed.bit_count())
    return best


def compare(tree, x, b):
    brute_cost = brute(tree, x)
    shape = encode(tree, x)
    for cap in range(1, b + 1):
        for strict in (False, True):
            reference = tuple(
                min(brute_cost.get((strict, i, r), len(tree) + 1) for r in range(1, cap + 1))
                for i in range(4)
            )
            actual = states(shape, cap, strict)
            require(reference == actual, shape, cap, strict, reference, actual)


def main():
    counts = Counter()
    envelope = {}
    for n in range(2, 12):
        for tree in nx.nonisomorphic_trees(n):
            X, Y = parts(tree)
            a, b = len(X), len(Y)
            counts["trees"] += 1
            for x in {next(iter(X)), next(iter(Y))}:
                compare(tree, x, b)
                counts["root caps"] += b
            for h in range(1, a + 2):
                d = degree(tree, h)
                key = (a, b, h)
                envelope[key] = max(envelope.get(key, -1), b if d is None else d)
    for (a, b, h), answer in envelope.items():
        pred = universal_degree(a, b, h)
        require((b if pred is None else pred) == answer, "degree", a, b, h, pred, answer)
    for a in range(1, 55):
        for b in range(a, 4 * a + 5):
            for h in range(1, a + 1):
                budget = max(0, a - 1 - h)
                d = next((r - 1 for r in range(1, b + 1) if worst(a, b, r) <= budget), None)
                require(d == universal_degree(a, b, h), "inverse", a, b, h, d)
                counts["inversions"] += 1
    small = combine([profile(14, i, 3) for i in range(3)])
    require(small["trees"] == 5446 and small["tests"] == 42081, "profile", small)
    print("Direct independent and unrestricted deletion", dict(counts))
    print("Optimal bounds and examples with at most two ordinary deletions", small)


if __name__ == "__main__":
    main()
