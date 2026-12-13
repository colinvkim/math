"""Small deterministic design checks and a direct R_453 >= 1135 witness."""

from itertools import combinations
from math import comb, gcd, isqrt


def require(value, why):
    if not value:
        raise ValueError(why)


def complement_schlaefli():
    labels = ([(t, i) for t in "ab" for i in range(6)] +
              [("c", frozenset(p)) for p in combinations(range(6), 2)])

    def adjacent(x, y):
        t, i = x
        u, j = y
        if u != "c":
            return t != u and i != j
        if t != "c":
            return i in j
        return i.isdisjoint(j)

    edges = [set() for _ in labels]
    for i, j in combinations(range(27), 2):
        if adjacent(labels[i], labels[j]):
            edges[i].add(j)
            edges[j].add(i)
    require(all(len(row) == 10 for row in edges), "base degrees")
    for i, j in combinations(range(27), 2):
        require(len(edges[i] & edges[j]) == (1 if j in edges[i] else 5), "base pairs")
    return edges


def check_453():
    base = complement_schlaefli()
    t, n = 42, 453
    order = 27*t
    rows = []
    all_bits = (1 << t)-1
    for x in range(order):
        i, k = divmod(x, t)
        row = 0
        for j in range(27):
            if j == i:
                continue
            step = 1 if j > i else -1
            nb = all_bits if j in base[i] else (1 << k) | (1 << ((k+step) % t))
            row |= nb << (j*t)
        require(row.bit_count() == n-1 and (row >> x) & 1 == 0, "star or loop")
        rows.append(row)
    low = order
    for x, y in combinations(range(order), 2):
        blue = (rows[x] >> y) & 1
        require(blue == (rows[y] >> x) & 1, "asymmetry")
        if not blue:
            # The red closed union is the complement of this intersection.
            low = min(low, (rows[x] & rows[y]).bit_count())
    require(low >= 230 and order-low < 2*n, "red bistar")
    print("n", n, "order", order, "degree", n-1, "minimum common", low)


def ranks(t, prime, alpha):
    degree = 0
    while prime**degree < t:
        degree += 1
    keys = []
    for z in range(t):
        coeffs = [(z // prime**i) % prime for i in range(degree)]
        key = 0
        for j in range(degree):
            digit = sum(coeffs[i]*comb(i, j)*alpha**(i-j) for i in range(j, degree)) % prime
            key = prime*key + digit
        keys.append(key)
    require(len(set(keys)) == t, "coordinate collision")
    ordered = sorted(range(t), key=keys.__getitem__)
    inv = [0]*t
    for i, j in enumerate(ordered):
        inv[j] = i
    return inv, degree


def constructions(v, t, prime, square):
    r = isqrt(t)
    if square:
        require(r*r == t and all(gcd(r, a) == 1 for a in range(1, v-1)), "unit")
    require(prime >= v and all(prime % i for i in range(2, isqrt(prime)+1)), "prime")
    target = [[0]*v for _ in range(v)]
    width = r if square else t
    for i, j in combinations(range(v), 2):
        a = (17*i+11*j+1) % (width+1)
        target[i][j] = target[j][i] = a
    proj = [{} for _ in range(v)]
    for i in range(v):
        for a, j in enumerate(x for x in range(v) if x != i):
            if square:
                proj[i][j] = [(z//r+a*(z % r)) % r for z in range(t)]
            else:
                proj[i][j], length = ranks(t, prime, a)
    # Store the actual neighborhoods in each of the v classes as bit sets.
    rows = [[0]*v for _ in range(t*v)]
    for i, j in combinations(range(v), 2):
        for u, first in enumerate(proj[i][j]):
            for z, second in enumerate(proj[j][i]):
                if (first+second) % width < target[i][j]:
                    rows[t*i+u][j] |= 1 << z
                    rows[t*j+z][i] |= 1 << u
    for x, row in enumerate(rows):
        require(all(bits.bit_count()*width == target[x//t][k]*t
                    for k, bits in enumerate(row)), "prescribed degree")
    worst = 0
    for x, y in combinations(range(t*v), 2):
        i, j = x//t, y//t
        if i == j:
            continue
        for k, (a, b) in enumerate(zip(rows[x], rows[y], strict=True)):
            expected = a.bit_count()*b.bit_count()
            worst = max(worst, abs(t*(a & b).bit_count()-expected))
    # Check a concrete bound from at most 3L' terms per cyclic interval,
    # L'=1+(prime-1)*length. The product has 9L'^2 terms and replacing
    # interval lengths by rank fractions contributes at most 6L'.
    if square:
        require(worst == 0, "product error on square")
    else:
        size = 1+(prime-1)*length
        require(worst <= t*(9*size**2+6*size), "digit discrepancy")
    print("square" if square else "Faure", v, t, "largest error times size", worst)


if __name__ == "__main__":
    check_453()
    for t in [2, 7, 19, 42, 125, 162]:
        constructions(5, t, 5, False)
    for t in [25, 49, 121, 169]:
        constructions(5, t, 5, True)
