"""Independent tests of the star formula in SLOTS.md.

One test embeds the complete tree by enumerating covers and matchings. The
other assigns columns to local demands. Matrices are exhaustive up to column
permutations within the ranges below, including unused and repeated types.
"""

from itertools import combinations_with_replacement, permutations

import networkx as nx


def assignment(demands, columns, z):
    """Assign disjoint sets of rows to positive demands."""
    if len(demands) > len(columns):
        return False
    positive = sorted((d for d in demands if d), reverse=True)
    for selected in permutations(columns, len(positive)):
        options = [
            bits for bits, count in zip(selected, positive, strict=True) for _ in range(count)
        ]
        if any(
            all(options[i] & (1 << row) for i, row in enumerate(rows))
            for rows in permutations(range(z), len(options))
        ):
            return True
    return False


def covers(tree, a):
    """All maps of all covers of size at most a into a red clique."""
    vertices = list(tree)
    for bits in range(1 << len(tree)):
        if bits.bit_count() > a:
            continue
        cover = [v for i, v in enumerate(vertices) if (bits >> i) & 1]
        if not all(u in cover or v in cover for u, v in tree.edges):
            continue
        others = set(vertices).difference(cover)
        for positions in permutations(range(a), len(cover)):
            f = dict(zip(cover, positions, strict=True))
            yield [sum(1 << f[u] for u in tree[v]) for v in others]


def direct(mapped, columns, z, n):
    """Test an injective embedding, allowing any tree edge inside the clique."""
    possible = [col | (1 << z) for col in columns] + [(1 << z) - 1] * n
    for required in mapped:
        # Build the matching recursively, extending the most restricted point first.
        options = sorted(
            ([i for i, slot in enumerate(possible) if slot & need == need] for need in required),
            key=len,
        )

        def extend(i, used, options=options):
            return i == len(options) or any(
                j not in used and extend(i + 1, used | {j}) for j in options[i]
            )

        if extend(0, set()):
            return True
    return False


def test(tree, x):
    z = len(x) - 1
    demands = [[tree.degree[y] - 1 for y in tree[u]] for u in x]
    tau = min(map(len, demands))
    trimmed = min(max(values) for values in demands)
    top = max(map(len, demands))
    mapped = tuple(covers(tree, z + 1))
    tested = safe = 0
    best = [-1] * 5
    for q in range(6):
        for columns in combinations_with_replacement(range(1 << z), q):
            c = max((sum(not (col & (1 << i)) for col in columns) for i in range(z)), default=0)
            local = any(assignment(d, columns, z) for d in demands)
            if direct(mapped, columns, z, len(tree)) != local:
                raise ValueError(("row assignment", tree.edges, columns, demands))
            tested += 1
            if not local:
                safe += 1
                if q > max(z * c, tau - 1):
                    raise ValueError(("full columns", tree.edges, columns))
                for k in range(c, len(best)):
                    best[k] = q
    for c, q in enumerate(best):
        if z and trimmed == 1 and c + 1 >= top and q != c:
            raise ValueError(("unit slope", tree.edges, c, q))
        if trimmed == z and q != min(5, max(z * c, tau - 1)):
            raise ValueError(("universal neighbor", tree.edges, c, q))
    return tested, safe


def main():
    total = safe = count = 0
    for n in range(3, 10):
        for tree in nx.nonisomorphic_trees(n):
            left, right = nx.bipartite.sets(tree)
            x = min((left, right), key=len)
            if min(tree.degree[u] for u in x) < 2:
                continue
            tested, avoided = test(tree, x)
            total += tested
            safe += avoided
            count += 1
    if not 0 < safe < total or not count:
        raise RuntimeError("Both outcomes required")
    print("trees, matrix comparisons, safe", count, total, safe)


if __name__ == "__main__":
    main()
