"""Exact orbit counts for low-degree attachments, using the component decomposition."""

from functools import cache
from itertools import product
from math import factorial


def _blocks(remaining):
    """All partitions of a subset into pairs and singletons."""
    if not remaining:
        yield frozenset()
        return
    u, *tail = remaining
    for rest in _blocks(tail):
        yield rest
        yield rest | {(u,)}
    for i, v in enumerate(tail):
        for rest in _blocks(tail[:i] + tail[i + 1 :]):
            yield rest | {(u, v)}


def _lifts(caps, group):
    # At a capacity-two port either choice of the first copy determines the second.
    for perm in group:
        for shift in product(*(range(c) for c in caps)):
            yield {
                (i, j): (perm[i], (j + shift[i]) % c) for i, c in enumerate(caps) for j in range(c)
            }


def _factors(data, mapping):
    def image(block):
        return tuple(sorted(mapping[u] for u in block))

    if any(image(b) not in data for b in data):
        return None
    todo = set(data)
    factors = []
    while todo:
        first = todo.pop()
        sibling = len(first) == 2 and first[0][0] == first[1][0]
        size = 1
        b = image(first)
        while b != first:
            todo.remove(b)
            size += 1
            b = image(b)
        factors.append((size, 1 + int(sibling)))
    return tuple(sorted(factors))


def counts(limit, degree, caps=(), group=None):
    """Return E_0,...,E_limit; list every group element as a tuple of port images."""
    caps = tuple(caps)
    if limit < 0 or degree not in (0, 1, 2) or not all(1 <= c <= degree for c in caps):
        raise ValueError("Invalid order or capacities")
    identity = tuple(range(len(caps)))
    group = {identity} if group is None else {tuple(g) for g in group}
    if identity not in group or any(
        tuple(sorted(p)) != identity or tuple(caps[i] for i in p) != caps for p in group
    ):
        raise ValueError("Expected permutations preserving capacities, including the identity")
    if any(tuple(g[i] for i in h) not in group for g in group for h in group):
        raise ValueError("List the full group, not just generators")
    if degree == 0:
        return [1] * (limit + 1)
    if degree == 1:
        subsets = {
            min(tuple(sorted(g[i] for i in identity if x[i])) for g in group)
            for x in product((0, 1), repeat=len(caps))
        }
        return [
            sum(1 + (n - len(s)) // 2 for s in subsets if len(s) <= n) for n in range(limit + 1)
        ]
    base = [1] + [0] * limit
    for j in range(1, limit + 1):
        for _ in range(1 + int(j >= 3)):
            for u in range(j, limit + 1):
                base[u] += base[u - j]

    @cache
    def coefficient(factors):
        poly = base.copy()
        for size, minimum in factors:
            for i in range(size, limit + 1):
                poly[i] += poly[i - size]
            power = minimum * size
            poly = [0] * min(power, limit + 1) + poly[: max(0, limit + 1 - power)]
        return poly

    slots = [(i, j) for i, c in enumerate(caps) for j in range(c)]
    numerator = [0] * (limit + 1)
    for mapping in _lifts(caps, group):
        for data in _blocks(slots):
            factors = _factors(data, mapping)
            if factors is not None:
                for j, value in enumerate(coefficient(factors)):
                    numerator[j] += value
    size = len(group)
    for c in caps:
        size *= factorial(c)
    if any(x % size for x in numerator):
        raise ArithmeticError("Nonintegral orbit count")
    return [x // size for x in numerator]
