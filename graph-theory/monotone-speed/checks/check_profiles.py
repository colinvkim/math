"""Cross-check component assembly, label normalization and depth-root choices."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, factorial

import networkx as nx

LIMIT = 6
SAMPLE = 3
EMPTY = frozenset([()])


def require(ok, *witness):
    if not ok:
        raise ArithmeticError(witness)


@cache
def join(left, right):
    """For order at most three the sorted degree list determines the induced graph."""
    return frozenset(tuple(sorted(a + b)) for a in left for b in right if len(a) + len(b) <= SAMPLE)


def profile(rows):
    return frozenset(
        tuple(sorted((rows[v] & subset).bit_count() for v in vertices))
        for size in range(min(SAMPLE, len(rows)) + 1)
        for vertices in combinations(range(len(rows)), size)
        for subset in [sum(1 << v for v in vertices)]
    )


@cache
def remove(rows, index):
    below = (1 << index) - 1
    return tuple((r & below) | ((r >> 1) & ~below) for i, r in enumerate(rows) if i != index)


def component(rows):
    # Bit mask of the component containing vertex zero.
    seen = 1
    while True:
        before = seen
        for i, r in enumerate(rows):
            if (seen >> i) & 1:
                seen |= r
        if seen == before:
            return seen


@cache
def depth(rows):
    if not rows:
        return 0
    mask = component(rows)
    if mask == (1 << len(rows)) - 1:
        return 1 + min(depth(remove(rows, i)) for i in range(len(rows)))
    left = right = rows
    for i in reversed(range(len(rows))):
        if (mask >> i) & 1:
            right = remove(right, i)
        else:
            left = remove(left, i)
    return max(depth(left), depth(right))


def labelled():
    for n in range(LIMIT + 1):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            rows = [0] * n
            for i, (u, v) in enumerate(pairs):
                if (mask >> i) & 1:
                    rows[u] |= 1 << v
                    rows[v] |= 1 << u
            yield tuple(rows)


def unlabelled():
    for graph in nx.graph_atlas_g():
        if len(graph) <= LIMIT:
            yield tuple(sum(1 << w for w in graph[v]) for v in range(len(graph)))


def assemble(connected, labels, limit):
    # Group items by (order, profile). Compare the entire clipped-profile
    # convolution against a reference classification of whole graphs.
    result = Counter({(0, EMPTY): 1})
    for (j, item), count in connected.items():
        new = Counter()
        power = EMPTY
        for k in range(limit // j + 1):
            if labels:
                weight = Fraction(count, factorial(j)) ** k / factorial(k)
            else:
                weight = comb(count + k - 1, k)
            for (n, sample), value in result.items():
                if n + j * k <= limit:
                    new[n + j * k, join(sample, power)] += value * weight
            if k < SAMPLE:
                power = join(power, item)
            else:
                require(join(power, item) == power, "clipping", k, item)
        result = new
    if labels:
        for key in result:
            result[key] *= factorial(key[0])
    return result


def run(graphs, labels):
    reference, connected = Counter(), Counter()
    pointed = Counter()
    children = [Counter() for _ in range(LIMIT + 1)]
    for rows in graphs:
        n = len(rows)
        info = profile(rows)
        reference[n, info] += 1
        if not n or component(rows).bit_count() != n:
            continue
        connected[n, info] += 1
        if labels:
            # Count labelled connected graphs with an admissible root in two ways.
            # Each child must have a nonempty set of neighbors of the new root.
            for bound in range(1, LIMIT + 1):
                if depth(rows) < bound and n < LIMIT:
                    children[bound][n, EMPTY] += (1 << n) - 1
                pointed[bound, n] += sum(depth(remove(rows, i)) < bound for i in range(n))
    require(reference == assemble(connected, labels, LIMIT), "profiles", labels)
    if labels:
        for bound in range(1, LIMIT + 1):
            counts = assemble(children[bound], True, LIMIT - 1)
            for n in range(1, LIMIT + 1):
                require(n * counts[n - 1, EMPTY] == pointed[bound, n], "rooting", bound, n)
    print(
        "Labelled" if labels else "Unlabelled",
        "graphs, connected, order/profile classes",
        sum(reference.values()),
        sum(connected.values()),
        len(reference),
    )


if __name__ == "__main__":
    run(unlabelled(), False)
    run(labelled(), True)
