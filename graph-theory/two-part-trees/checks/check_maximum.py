"""Arithmetic and finite graph checks for the classification, without asymptotic extrapolation."""

from itertools import combinations_with_replacement

from networkx import graph_atlas_g

# Twice the bound B_D in PLATEAU, to avoid floating-point comparisons.
CUT = {0: 0, 4: 4, 6: 6, 7: 1, 8: 2, 9: 1, 11: -1, 12: -2, 13: -1, 14: -2, 15: -1, 16: 0, 18: -2}


def cutoff(n, k):
    a, g = divmod(n, 10)
    twice = 2 * k - n
    options = []
    for r in (0, 1):
        threshold = CUT.get(g + 10 * r)
        if threshold is not None and twice >= threshold:
            if (twice - threshold) % 2:
                raise ValueError((n, k, threshold))
            options.append((21 * a + 2 * g + 1 - r, (twice - threshold) // 2))
    return max(options)


def residues():
    cases = 0
    for g in range(10):
        n = 10**80 + g
        for k in range((n + 1) // 2, n // 2 + 50):
            value, j = cutoff(n, k)
            twice = 2 * k - n
            deduction = g in (1, 2, 3, 5) or twice < {4: 4, 6: 6, 8: 2}.get(g, 0)
            if value != 21 * (n // 10) + 2 * g + 1 - int(deduction):
                raise ValueError((n, k, value, j))
            if cutoff(n, k - j)[0] != value:
                raise ValueError(("last", n, k, j))
            for r in (0, 1):
                if 21 * (n // 10) + 2 * g + 1 - r == value and CUT[g + 10 * r] <= twice - 2 * j - 2:
                    raise ValueError(("first excluded", n, k, j))
            cases += 1
    for s in range(5):
        a = 10**80
        k = 5 * a + s
        if cutoff(2 * k - 1, k) != (21 * a + (-2, 2, 6, 10, 15)[s], int(1 <= s <= 3)):
            raise ValueError(("ratio two", s))
    return cases


def partitions(n, top):
    if n == 0:
        yield ()
    else:
        for a in range(min(n, top), 0, -1):
            for rest in partitions(n - a, a):
                yield (a, *rest)


def count_shapes():
    # Enumerate full shapes including the unique distinguished part. Compare
    # with the generating series for the size left after removing it.
    p = [1] + [0] * 35
    for j in range(1, len(p)):
        for h in range(j, len(p)):
            p[h] += p[h - j]
    tests = 0
    for h in range(1, len(p)):
        counts = [0] * (h + 1)
        for shape in partitions(h, h):
            counts[h - shape[0]] += 1
        for j in range((h - 1) // 2 + 1):
            if sum(counts[: j + 1]) != sum(p[: j + 1]):
                raise ValueError(("partitions", h, j))
            tests += 1
    return tests


def graph_checks():
    # Graph Atlas: find the exact nonedge maximum with repetitions.
    best = {}
    graphs = 0
    for g in graph_atlas_g():
        if not g:
            continue
        size = len(g)
        d = max(dict(g.degree).values())
        c = min(
            len(g[u].keys() & g[v].keys())
            for u, v in combinations_with_replacement(g, 2)
            if not g.has_edge(u, v)
        )
        for cap in range(d, 8):
            best[size, cap] = max(best.get((size, cap), -1), c)
        graphs += 1
    tests = 0
    for n in range(1, 7):
        for cap in range(7):
            val = best[n, cap]
            if best[n + 1, cap] > val + 1 or best[n + 1, cap + 1] < val:
                raise ValueError(("deletion or twin", n, cap, val))
            tests += 1
    return graphs, tests


if __name__ == "__main__":
    print("Residue comparisons and five ratio-two rows", residues())
    print("Partition cutoffs", count_shapes())
    print("Atlas graphs and order-cap tests", *graph_checks())
