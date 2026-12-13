"""Exact finite checks of ordered witnesses and the directed cut in PACKING.md."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations
from math import prod
from random import Random


def subsets(items):
    for k in range(len(items) + 1):
        for chosen in combinations(items, k):
            yield frozenset(chosen)


def words(items):
    for size in range(1, len(items) + 1):
        yield from permutations(items, size)


def witnesses():
    rng = Random(98273)
    total = outcomes = extra = 0
    labels = frozenset(range(5))
    for _ in range(20):
        beta = {x: F(rng.randrange(1, 10), 96) for x in labels}
        # Include a positive point meeting every constraint, empty masks
        # and partially overlapping lists. Compute each intersection directly.
        sites = [(s, F(rng.randrange(5), 1 + len(s))) for s in subsets(labels)]
        sites.append((labels, F(1, 7)))
        mass = {s: sum(v for t, v in sites if s <= t) for s in subsets(labels)}

        def step(J, x, mass=mass):
            return (mass[J] - mass[J | {x}]) / mass[J]

        def cost(word, beta=beta, step=step):
            return prod(8 * beta[x] + 2 * step(frozenset(word[:i]), x) for i, x in enumerate(word))

        for q in subsets(labels):
            if sum(beta[x] for x in q) <= F(1, 8):
                continue
            total += 1
            target = min(
                len(omit) for omit in subsets(q) if sum(beta[x] for x in q - omit) <= F(1, 8)
            )

            # Check by explicitly summing every terminal word probability.
            def ends(word, weight, q=q, mass=mass, target=target, beta=beta, step=step):
                J = frozenset(word)
                if len(J) >= target and mass[J] <= 2 * mass[q]:
                    yield word, weight
                    return
                probs = {x: beta[x] if len(J) < target else step(J, x) for x in q - J}
                denom = sum(probs.values())
                if denom <= 0:
                    raise ValueError("Witness stuck")
                for x, p in probs.items():
                    if p:
                        yield from ends(word + (x,), weight * p / denom)

            leaves = dict(ends((), F(1)))
            if sum(leaves.values()) != 1:
                raise ValueError("Probability lost")
            for w, p in leaves.items():
                outcomes += 1
                extra += len(w) > target
                J = frozenset(w)
                if len(J) < target or mass[J] > 2 * mass[q] or p > cost(w):
                    raise ValueError(("short witness", q, w, p))
            rhs = sum(2 * len(w) * cost(w) / mass[frozenset(w)] for w in words(q))
            if target / mass[q] > rhs:
                raise ValueError(("deletion cost", q))
    if not total or not extra:
        raise RuntimeError("Failed to exercise both sampling stages")
    print("expensive sets, witness words, extended words", total, outcomes, extra)


def cuts():
    # Present pairs are determined by putting four labels at prescribed
    # vertices. Repeated walk vertices and asymmetric steps are deliberate.
    Q = [{0, 1, 2, 3}, {0, 1, 3}, {1, 2}]
    alphabet = [(i, w) for i, neighborhood in enumerate(Q) for w in words(sorted(neighborhood))]
    keys = {pair: frozenset(pair[1]) for pair in alphabet}

    def walks(path=(), seen=frozenset()):
        if path:
            yield path
        for pair in alphabet:
            if not seen.intersection(keys[pair]):
                yield from walks(path + (pair,), seen | keys[pair])

    paths = set(walks())

    # Use independent small integer factors in place of all pair masses
    # and directed step weights. Their magnitudes play no role in the identity.
    def step(left, right):
        return 1 + ((sum(left[1]) + right[0] + 3 * left[0] + len(right[1])) % 7)

    def mass(p):
        return prod(2 + len(w) + i for i, w in p) * prod(
            step(p[i - 1], p[i]) for i in range(1, len(p))
        )

    values = {p: mass(p) for p in paths}
    direct = set()
    collisions = defaultdict(set)
    last = early = 0
    for p in paths:
        for t in alphabet:
            if p[-1][0] == t[0]:
                continue
            hits = [i + 1 for i, pair in enumerate(p) if keys[pair] & keys[t]]
            extended = p + (t,)
            if not hits:
                if extended not in paths or extended in direct:
                    raise ValueError("Noninjective disjoint append")
                direct.add(extended)
                continue
            i = hits[-1]
            last += i == len(p)
            early += i < len(p)
            u, v = extended[:i], extended[i:]
            if u not in paths or v not in paths or u in collisions[v]:
                raise ValueError("Noninjective or invalid cut")
            if mass(extended) != values[u] * step(u[-1], v[0]) * values[v]:
                raise ValueError("Directed step lost")
            collisions[v].add(u)
    # Independent sum over all walks through any letter of the final word.
    through = {
        i: sum(value for p, value in values.items() if any(i in w for _, w in p)) for i in range(4)
    }
    for v, prefixes in collisions.items():
        if sum(values[u] for u in prefixes) > sum(through[i] for i in v[-1][1]):
            raise ValueError("Prefix charge exceeded")
    if not (last and early and direct):
        raise ValueError("Missing case")
    print("walks, disjoint, last-pair hits, earlier hits", len(paths), len(direct), last, early)


if __name__ == "__main__":
    witnesses()
    cuts()
