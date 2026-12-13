"""An independent integer verifier for the seven-vertex inequalities.

Enumerate isomorphism representatives by adjoining a vertex in every
possible way. For each representative evaluate every permutation using
fixed-root integer tables. The check needs only the standard library.
"""

from itertools import combinations, permutations
from math import comb
from pathlib import Path
import json


def bit(i, j):
    return 1 << (comb(max(i, j), 2) + min(i, j))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def orders(n):
    """For each permutation, a cheap map on masks in three 7-bit chunks."""
    for perm in permutations(range(n)):
        image = [bit(perm[i], perm[j]) for j in range(n) for i in range(j)]
        image += [0] * (21 - len(image))
        chunks = []
        for start in (0, 7, 14):
            table = [0]
            for value in image[start:start + 7]:
                table += [v + value for v in table]
            chunks.append(table)
        yield tuple(chunks)


def palette(n):
    if n == 1:
        return [0]
    smaller = palette(n - 1)
    tables = list(orders(n))
    found = bytearray(1 << comb(n, 2))
    reps = []
    for mask in smaller:
        for ext in range(1 << (n - 1)):
            value = mask + (ext << comb(n - 1, 2))
            if found[value]:
                continue
            reps.append(value)
            x, y, z = value & 127, (value >> 7) & 127, value >> 14
            for a, b, c in tables:
                found[a[x] + b[y] + c[z]] = 1
    require(all(found), "missing orbit")
    return reps


def extension(t, u):
    """Minimize only the nonroot bits over all orders of the new points."""
    def rep(mask):
        candidates = []
        for extra in permutations(range(t, t + u)):
            order = (*range(t), *extra)
            candidates.append(sum(
                bit(i, j) for j in range(t, t + u) for i in range(j)
                if mask & bit(order[i], order[j])))
        return min(candidates)
    b = comb(t, 2)
    k = comb(t + u, 2) - b
    canonical = [rep(x << b) for x in range(1 << k)]
    index = {v: i for i, v in enumerate(sorted(set(canonical)))}
    return [index[v] for v in canonical]


def assemble(rows, mass, cap, minimum, edge, multiplier):
    require(0 < minimum < cap and 2 * cap <= mass and mass % 21 == 0, "parameters")
    require(type(multiplier) is int and multiplier > 0, "multiplier")
    scores = [0] * (1 << 21)
    for t in range(1, 7):
        u = (7 - t) // 2
        index = extension(t, u)
        d = max(index) + 1
        offset = comb(t, 2)
        after = comb(t + u, 2)
        end = t + 2 * u
        right = []
        for v in range(1 << (comb(end, 2) - after)):
            mask = v << after
            # Induced graph on the roots and the second extension.
            h = sum(bit(i, j) for j in range(t, t + u) for i in range(j)
                    if mask & bit(i if i < t else i + u, j + u))
            right.append(index[h >> offset])
        for size, root, test, data in rows:
            require(type(size) is int and size in range(1, 7), "root count")
            if size != t:
                continue
            require(type(root) is int and 0 <= root < 1 << offset, "type")
            if u:
                require(len(data) and all(len(r) == d for r in data), "square dimensions")
                require(all(type(x) is int for row in data for x in row), "integer square")
                cols = list(zip(*data, strict=True))
                gram = [[multiplier * sum(x * y for x, y in zip(a, b, strict=True))
                         for b in cols] for a in cols]
            else:
                require(type(data) is int and data >= 0, "nonnegative weight")
                gram = [[data]]
            if t % 2:
                require(test == [], "unexpected mark")
                terms = [(0, mass // 21)]
            else:
                require(len(test) == 1 and len(test[0]) in (1, 2), "mark")
                mark = test[0]
                require(all(type(i) is int and i in range(t) for i in mark), "indices")
                require(len(set(mark)) == len(mark), "repeated index")
                terms = []
                for v in range(64):
                    value = mass if all((v >> i) & 1 for i in mark) else 0
                    if len(mark) == 1:
                        factor = cap - value
                    else:
                        factor = value - (edge if root & bit(*mark) else minimum)
                    terms.append((v << 15, factor))
            for hi, j in enumerate(right):
                prefix = (hi << after) + root
                for lo, i in enumerate(index):
                    base = prefix + (lo << offset)
                    xy = gram[i][j]
                    if xy:
                        for last, factor in terms:
                            scores[last + base] += factor * xy
    return scores


def obstruction(mask):
    for a, b, c in combinations(range(7), 3):
        if all(mask & bit(i, j) for i, j in [(a, b), (b, c), (c, a)]):
            if any(not any(mask & bit(i, x) for i in (a, b, c))
                   for x in set(range(7)) - {a, b, c}):
                return True
    return False


def verify(path, mass, cap, minimum, edge, boundary=False, *, k4free=False):
    data = json.loads(Path(path).read_text())
    if boundary:
        expected = ([2, 1], 21, 10, 6, 2) if k4free else ([8, 3], 63, 30, 18, 8)
        require((data["edge"], mass, cap, minimum, edge) == expected, "wrong boundary")
        rows, multiplier = data["rows"], data["multiplier"]
    else:
        require(edge == 2 * minimum - cap, "edge bound")
        rows, multiplier = data, 1
    print(Path(path).name, "rows", len(rows), "parameters", mass, cap, minimum, edge)
    scores = assemble(rows, mass, cap, minimum, edge, multiplier)
    tables = list(orders(7))
    results = {}
    for mask in palette(7):
        x, y, z = mask & 127, (mask >> 7) & 127, mask >> 14
        results[mask] = sum(scores[a[x] + b[y] + c[z]] for a, b, c in tables)
    require(len(results) == 1044 and len(tables) == 5040, "order")
    if k4free:
        # A four-clique is present exactly when a permutation puts six
        # edges into the first six positions of the mask.
        quads = {a[63] for a, _, _ in tables}
        require(len(quads) == 35, "missing four-subset")
        results = {key: val for key, val in results.items()
                   if not any(key & quad == quad for quad in quads)}
        require(len(results) == 685, "wrong number of K4-free orbits")
    print("orbits", len(results), "permutations", len(tables),
          "max", max(results.values()), "sum", sum(results.values()))
    if boundary:
        bad = [v for key, v in results.items() if obstruction(key)]
        require((k4free or len(bad) == 742) and bad and max(bad) < 0,
                "triangle plus isolate")
        require(max(results.values()) == 0 and sum(v == 0 for v in results.values()) == 199,
                "unexpected zeros")
        print("critical orbits", len(bad), "max", max(bad))
    else:
        require(max(results.values()) < 0, "unseparated graph")


if __name__ == "__main__":
    verify(Path(__file__).with_name("star.json"), 63, 25, 13, 1)
