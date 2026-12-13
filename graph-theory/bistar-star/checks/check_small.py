"""Direct witnesses and residual exhaustion at n=5,6 for the bistar-star problem."""

from itertools import combinations, combinations_with_replacement


def require(value, message):
    if not value:
        raise ValueError(message)


def check_avoids(vertices, blue, n):
    """Test the red leaves by disjoint allocation, without the codegree formula."""
    V = set(vertices)
    require(len(V) == len(vertices), "duplicate vertex")
    for x in V:
        require(x not in blue[x] and blue[x] <= V and len(blue[x]) < n, "bad blue degree")
        for y in blue[x]:
            require(x in blue[y], "asymmetric")
    for x, y in combinations(vertices, 2):
        if y in blue[x]:
            continue
        A = V - {x, y} - blue[x]
        B = V - {x, y} - blue[y]
        # Use as many private neighbors as possible before taking from B.
        used = max(0, n - 1 - len(A - B))
        require(len(A) < n - 1 or len(B) - used < n - 1, "red bistar")


def lower(n):
    if n == 4:
        sites = list(range(8))
        g = {i: {(i + a) % 8 for a in (-1, 1, 4)} for i in sites}
    else:
        t, e = divmod(n - 1, 2)
        sites = [(i, j) for i in range(5) for j in range(t + (i < 2 * e))]
        g = {x: {y for y in sites if (x[0] - y[0]) % 5 in [1, 4]} for x in sites}
        require(len(sites) == (5 * (n - 1)) // 2, "order")
    check_avoids(sites, g, n)


def extension(n, labels):
    """Try every row that supplies the two missed symbols twice."""
    m = len(labels)
    rows = []
    for i, label in enumerate(labels):
        opts = []
        for size in range(n - 2):
            for r in combinations([j for j in range(m) if j != i], size):
                if all(sum(a in labels[j] for j in r) >= 2
                       for a in set(range(4)) - set(label)):
                    opts.append(set(r))
        rows.append(opts)

    def visit(known):
        i = len(known)
        if i != m:
            for row in rows[i]:
                if all((j in row) == (i in prev) for j, prev in enumerate(known)):
                    yield from visit([*known, row])
            return
        # Build the entire blue graph on vertices 0,...,2n.
        blue = {j: set() for j in range(2 * n + 1)}
        for j in range(4):
            blue[j].add(4)
            blue[4].add(j)
        for j, label in enumerate(labels):
            blue[5+j].update(5+k for k in known[j])
            for a in label:
                blue[5+j].add(a)
                blue[a].add(5+j)
        require(max(map(len, blue.values())) < n, "bad reconstructed degree")
        # Test the full obstruction directly, including both centers.
        has_tree = False
        for x, y in combinations(blue, 2):
            if y in blue[x]:
                continue
            red_x = set(blue) - {x, y} - blue[x]
            red_y = set(blue) - {x, y} - blue[y]
            if any(len(red_y.difference(take)) >= n - 1
                   for take in combinations(red_x, n - 1)):
                has_tree = True
                break
        require(has_tree, "avoiding extension survived")
        yield 1

    return sum(visit([]))


def upper(n):
    possible = [d for d in range(n) if 2 * (2*n - d) <= d * (n - 2)]
    if n == 4:
        require(not possible, "degree bound")
        return
    require(possible == list(range(4, n)), "degree count")
    # A 5-regular graph at n=6 would have odd degree sum.
    require(n == 5 or (2*n + 1) * 5 % 2 == 1, "regularity")
    pairs = list(combinations(range(4), 2))
    total = 0
    cases = 0
    for group in combinations_with_replacement(pairs, 2*n - 4):
        if any(sum(i in label for label in group) != n-2 for i in range(4)):
            continue
        if set(group) != set(pairs):
            continue
        cases += 1
        total += extension(n, group)
    require((cases, total) == {5: (1, 0), 6: (3, 204)}[n], "unexpected row count")
    print("n", n, "label multisets", cases, "symmetric extensions", total, "avoiding", 0)


if __name__ == "__main__":
    for n in range(4, 7):
        upper(n)
    for n in range(4, 51):
        lower(n)
    print("lower witnesses verified for 4 <= n <= 50")
