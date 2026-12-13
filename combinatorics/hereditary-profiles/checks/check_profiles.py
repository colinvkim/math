"""Compare induced hypergraph types with two independent partition counts.

For each finite collection of stars or block classes take every vertex
subset up to the budget. Use all vertex permutations within connected
components to canonicalize the actual hyperedges. Count no colors or names.
"""

from functools import cache
from itertools import combinations, permutations


@cache
def canonical(n, edges):
    # Arbitrary bijections. Vertices with different degrees cannot be identified.
    degrees = [sum(x in e for e in edges) for x in range(n)]
    best = None
    for p in permutations(range(n)):
        if any(degrees[p[i]] > degrees[p[i + 1]] for i in range(n - 1)):
            continue
        inverse = {x: i for i, x in enumerate(p)}
        code = tuple(sorted(sum(1 << inverse[x] for x in e) for e in edges))
        if best is None or code < best:
            best = code
    return n, best


def components(vertices, edges):
    remaining = set(vertices)
    result = []
    while remaining:
        block = {next(iter(remaining))}
        while True:
            extended = block.union(*(set(e) for e in edges if not block.isdisjoint(e)))
            if extended == block:
                break
            block = extended
        remaining -= block
        order = sorted(block)
        local = tuple(tuple(order.index(x) for x in e) for e in edges if block.issuperset(e))
        result.append(canonical(len(block), local))
    return tuple(sorted(result))


def local(d, capacity, star):
    start = int(star)
    blocks = [tuple(range(start + i * d, start + (i + 1) * d)) for i in range(capacity)]
    edges = [(0, *b) for b in blocks] if star else [a + b for a, b in combinations(blocks, 2)]
    vertices = range(start + d * capacity)
    result = set()
    for k in range(len(vertices) + 1):
        for sample in combinations(vertices, k):
            inside = tuple(e for e in edges if set(e).issubset(sample))
            result.add(components(sample, inside))
    return result


def types(n, d, star):
    # A j-th largest nontrivial component has at most floor(n/j) vertices.
    # A separate pool of n isolated points represents incomplete or unseen classes.
    catalog = {((1, ()),) * i for i in range(n + 1)}
    j = 1
    while True:
        capacity = (n // j - int(star)) // d
        if capacity < 2 - int(star):
            break
        new = local(d, capacity, star)
        catalog = {
            tuple(sorted(a + b)) for a in catalog for b in new if sum(s for s, _ in a + b) <= n
        }
        j += 1
    return [sum(sum(s for s, _ in form) == m for form in catalog) for m in range(n + 1)]


def partitions(n, d):
    values = [1] + [0] * n
    for size in range(1, n + 1, d):
        for i in range(size, n + 1):
            values[i] += values[i - size]
    return values


def main():
    limit = 8
    ordinary = partitions(limit, 1)
    for d in range(2, 5):
        for star in (True, False):
            direct = types(limit, d, star)
            target = partitions(limit, d) if star else [ordinary[i // d] for i in range(limit + 1)]
            if direct != target:
                raise ValueError(("profile mismatch", d, star, direct, target))
            print("petals" if star else "two blocks", d, direct)


if __name__ == "__main__":
    main()
