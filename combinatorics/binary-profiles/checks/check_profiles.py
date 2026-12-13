"""Bounded independent checks for the interval witness and unmarked recovery."""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random

# 0 and 1 are symmetric (absent and mutual), 2 and 3 are opposite arcs.
REV = (0, 1, 3, 2)


def put(matrix, x, y, colour):
    matrix[x][y] = colour
    matrix[y][x] = REV[colour]


def module(matrix, unary, vertices):
    """Reference definition, testing the internal order by permutations."""
    vertices = tuple(vertices)
    if len({unary[x] for x in vertices}) > 1:
        return False
    for z in set(range(len(matrix))) - set(vertices):
        if len({matrix[x][z] for x in vertices}) > 1:
            return False
    return any(
        all(matrix[x][y] == 2 for x, y in combinations(order, 2))
        for order in permutations(vertices)
    )


def check_intervals():
    tests = 0
    needs_three = False
    for n, colours in ((4, range(4)), (5, (2, 3))):
        vertices = tuple(range(n))
        # Fix the endpoints 0,1 of a forward arc. Relabel to cover all such pairs.
        z_list = vertices[2:]
        other_pairs = tuple(combinations(vertices, 2))[1:]
        candidates = [(0, 1, *extra) for k in range(n - 1) for extra in combinations(z_list, k)]
        matrix = [[None] * n for _ in vertices]
        put(matrix, 0, 1, 2)
        for values in product(colours, repeat=len(other_pairs)):
            for (x, y), value in zip(other_pairs, values, strict=True):
                put(matrix, x, y, value)
            interval = (0, 1, *(z for z in z_list if matrix[0][z] != matrix[1][z]))
            for bits in product((0, 1), repeat=n - 2):
                unary = (0, 0, *bits)
                direct = any(module(matrix, unary, group) for group in candidates)
                if direct != module(matrix, unary, interval):
                    raise ValueError(("interval failure", matrix, unary))
                if n == 5 and not direct:
                    # Which third witnesses are indispensable after restriction?
                    if all(
                        module(
                            matrix_without(matrix, z),
                            unary[:z] + unary[z + 1 :],
                            tuple(i - (i > z) for i in interval if i != z),
                        )
                        for z in z_list
                    ):
                        needs_three = True
                tests += 1
    if not needs_three:
        raise ValueError("No example requiring three extra witnesses")
    return tests


def matrix_without(matrix, z):
    return [row[:z] + row[z + 1 :] for i, row in enumerate(matrix) if i != z]


def distances(matrix):
    return [
        [
            sum(a != b for a, b in zip(row, other, strict=True) if a is not None and b is not None)
            for other in matrix
        ]
        for row in matrix
    ]


def check_recovery():
    rng = Random(4319)
    paths = stars = 0
    for a, b, d in product((0, 1), range(4), (0, 1)):
        if a == b == d:
            continue
        background = ((a, b), (REV[b], d))
        for variant in range(2):
            for mode in ("stars", "paths"):
                rows, edges = [], set()
                if mode == "stars":
                    # Ten nontrivial components and both possible isolate choices.
                    for size in range(6, 16):
                        centre = len(rows)
                        rows.extend([1] + [0] * (size - 1))
                        edges.update((centre, centre + j) for j in range(1, size))
                    rows.extend([0, variant])
                    stars += 1
                else:
                    for size in (24, 8, 5, 2):
                        start = len(rows)
                        rows.extend(i % 2 for i in range(size))
                        edges.update((i, i + 1) for i in range(start, start + size - 1))
                    rows.extend([0, 1, variant, variant])
                    paths += 1
                n = len(rows)
                order = list(range(n))
                rng.shuffle(order)
                matrix = [[None] * n for _ in rows]
                for x, y in combinations(range(n), 2):
                    c = background[rows[x]][rows[y]]
                    if (x, y) in edges:
                        c = (c + rng.randrange(1, 4)) % 4
                    put(matrix, order[x], order[y], c)
                true_edges = {tuple(sorted((order[x], order[y]))) for x, y in edges}
                delta = distances(matrix)
                if mode == "stars":
                    threshold = 2 if b == a else n / 2
                    recovered = [
                        int(sum(d <= threshold for d in row) - 1 <= n / 2) for row in delta
                    ]
                    if any(recovered[order[i]] != rows[i] for i in range(n)):
                        raise ValueError(("star sort", background, variant))
                    found = {
                        (x, y)
                        for x, y in combinations(range(n), 2)
                        if matrix[x][y] != background[recovered[x]][recovered[y]]
                    }
                else:
                    groups = [[y for y in range(n) if row[y] <= 4] for row in delta]
                    found = set()
                    for x, row in enumerate(matrix):
                        for y in range(x + 1, n):
                            counts = Counter(row[z] for z in groups[y] if z != x)
                            colour, count = counts.most_common(1)[0]
                            if 2 * count <= counts.total():
                                raise ValueError("No strict majority")
                            if row[y] != colour:
                                found.add((x, y))
                if found != true_edges:
                    raise ValueError(("unmarked recovery", background, variant, mode))
    return stars, paths


if __name__ == "__main__":
    print("interval tests", check_intervals(), "including a necessary three-point witness")
    print("star and path tests", check_recovery())
