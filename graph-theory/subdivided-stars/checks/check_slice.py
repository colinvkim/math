"""Exact small vertex enumerations for the collision and support assertions."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import gcd


def unique_law(atoms, n, k):
    """Solve the uniform incidence constraints on a proposed positive support."""
    size = len(atoms)
    system = [[Fraction(i in atom) for atom in atoms] + [Fraction(k, n)] for i in range(n)]
    for col in range(size):
        pivot = next((i for i in range(col, n) if system[i][col]), None)
        if pivot is None:
            return None
        system[pivot], system[col] = system[col], system[pivot]
        divisor = system[col][col]
        system[col] = [x / divisor for x in system[col]]
        for i in range(n):
            if i != col and (factor := system[i][col]):
                system[i] = [x - factor * y for x, y in zip(system[i], system[col], strict=True)]
    if any(row[-1] for row in system[size:]):
        return None
    result = tuple(row[-1] for row in system[:size])
    return result if all(x > 0 for x in result) else None


def euclidean(n, k):
    ans = []
    a, b = k, n - k
    while a != b:
        a, b = sorted((a, b))
        ans.append(Fraction(a, n))
        b -= a
    return tuple(sorted([*ans, Fraction(a, n), Fraction(a, n)]))


def verify(n, k):
    # Vertices on an N-point ground set use at most N independent columns.
    all_atoms = list(combinations(range(n), k))
    low = Fraction(k * (n - k), n * n)
    high = low + Fraction(gcd(n, k) ** 2, n * n)
    laws = []
    best = []
    for size in range((n + k - 1) // k, n + 1):
        for subset in combinations(all_atoms, size):
            if len({i for atom in subset for i in atom}) != n:
                continue
            prob = unique_law(subset, n, k)
            if prob is None:
                continue
            val = sum(x * x for x in prob)
            if val > high or sum(prob) != 1:
                raise ValueError((n, k, subset, prob, val))
            if val == high:
                if tuple(sorted(prob)) != euclidean(n, k):
                    raise ValueError(("weights", n, k, subset, prob))
                best.append(set(subset))
            laws.append(dict(zip(subset, prob, strict=True)))
    if not best:
        raise ValueError(("no equality", n, k))
    above = 0
    for left, right in combinations_with_replacement(laws, 2):
        overlap = left.keys() & right.keys()
        score = sum(left[x] * right[x] for x in overlap)
        if score > low:
            if not any(s <= overlap for s in best):
                raise ValueError(("support", left, right))
            above += 1
    return len(laws), len(best), above


if __name__ == "__main__":
    totals = [0] * 3
    for n in range(2, 7):
        for k in range(1, n // 2 + 1):
            result = verify(n, k)
            totals = [a + b for a, b in zip(totals, result, strict=True)]
    print("Uniform k-subset laws through order 6 including complements by symmetry")
    print("Vertices, maximizers and pairs above the threshold", *totals)
