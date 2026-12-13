"""Exact Burnside sums for graphs of maximum degree at most d.

Every cycle of a permutation has a common remaining cap at its vertices.
Represent the multiset of cycles by (length, remaining cap, multiplicity).
Zero-cap cycles can be discarded. No randomization or floating-point counts.
"""

from collections import Counter
from functools import cache
from math import comb, factorial, gcd, prod


def canonical(groups):
    return tuple(sorted((length, cap, n) for (length, cap), n in groups.items() if n and cap))


@cache
def internal(length, budget):
    """Ways of spending at most budget per vertex inside one cycle."""
    pairs = (length - 1) // 2
    return sum(
        comb(pairs, j) * (1 + (length % 2 == 0 and 2 * j < budget))
        for j in range(min(pairs, budget // 2) + 1)
    )


@cache
def external(length, budget, other, cap, count):
    """All positive allocations to a class of other cycles, with multiplicities."""
    g = gcd(length, other)
    cost, loss = other // g, length // g
    limit = min(g, budget // cost, cap // loss)
    outcomes = []

    def visit(j, remaining, available, factor, updated):
        if j == 0:
            if remaining != budget:
                outcomes.append((budget - remaining, count - available, factor, updated))
            return
        for n in range(min(available, remaining // (j * cost)) + 1):
            left = cap - j * loss
            visit(
                j - 1,
                remaining - n * j * cost,
                available - n,
                factor * comb(available, n) * comb(g, j) ** n,
                updated + ((left, n),) if left and n else updated,
            )

    visit(limit, budget, count, 1, ())
    return tuple(outcomes)


@cache
def fixed(groups):
    if not groups:
        return 1
    length, budget, _ = groups[-1]
    rest = {(b, c): n for b, c, n in groups}
    rest[length, budget] -= 1
    others = canonical(rest)

    def visit(start, left):
        # No further external edges. Spend what is left internally or leave it unused.
        total = internal(length, left) * fixed(canonical(rest))
        if not left:
            return total
        for i in range(start, len(others)):
            b, c, n = others[i]
            for used, removed, factor, updated in external(length, left, b, c, n):
                rest[b, c] -= removed
                for cap, count in updated:
                    rest[b, cap] = rest.get((b, cap), 0) + count
                total += factor * visit(i + 1, left - used)
                for cap, count in updated:
                    rest[b, cap] -= count
                rest[b, c] += removed
        return total

    return visit(0, budget)


def labelled(caps):
    return fixed(canonical(Counter((1, cap) for cap in caps)))


def partitions(n, top):
    if not n:
        yield ()
    for m in range(min(n, top), 0, -1):
        for rest in partitions(n - m, m):
            yield (m, *rest)


def sum_by_support(n, d):
    """Number of labelled pairs (graph, automorphism) by size of support."""
    total = [0] * (n + 1)
    nf = factorial(n)
    for partition in partitions(n, n):
        mult = Counter(partition)
        centralizer = prod(b**r * factorial(r) for b, r in mult.items())
        groups = canonical({(b, d): r for b, r in mult.items()})
        total[n - mult[1]] += (nf // centralizer) * fixed(groups)
    return total


def transpositions(n, d):
    """Contribution of single transpositions with no permutation recursion."""
    return comb(n, 2) * sum(
        comb(n - 2, j) * labelled([d - 2] * j + [d] * (n - 2 - j))
        for e in (0, 1)
        for j in range(min(n - 2, d - e) + 1)
    )


def kappa(d):
    from fractions import Fraction

    return Fraction(factorial(d) ** 2, 2 * d**d) * sum(
        Fraction((d - 1) ** j, factorial(j)) for e in (0, 1) for j in range(d - e + 1)
    )
