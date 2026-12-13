"""Finite tests of the two splices used by (143) and (162) in NOTES.md.

The first test enumerates every distribution and ordering of up to seven
internal visits of two disjoint escaping paths in one interval. The second
tests oriented cycles with arbitrary subsets of available chord ends.
The reductions to those arrangements are mathematical hypotheses.
"""

from fractions import Fraction
from itertools import permutations, product


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def add_path(graph, vertices):
    for a, b in zip(vertices, vertices[1:]):
        graph.setdefault(a, set()).add(b)
        graph.setdefault(b, set()).add(a)


def simple_path(graph, path):
    return len(set(path)) == len(path) and all(
        b in graph[a] for a, b in zip(path, path[1:])
    )


def reference(graph, a, b, marked):
    """Independent exhaustive DFS, maximizing the number of marked visits."""
    best = -1
    seen = {a}

    def visit(v):
        nonlocal best
        if v == b:
            best = max(best, len(marked & seen))
            return
        for w in graph[v] - seen:
            seen.add(w)
            visit(w)
            seen.remove(w)

    visit(a)
    return best


def section(path, a, b):
    i, j = path.index(a), path.index(b)
    return path[i : j + 1] if i <= j else path[j : i + 1][::-1]


def escape_link(m, paths):
    """Return two paths. Either pairing between the two pairs of ends is legal."""
    for j in paths:
        if len(j) == 2:
            return list(range(m + 2)), j
    left = int(1 in paths[1])
    right = int(m in paths[1])
    if left == right:
        return [0] + section(paths[left], 1, m) + [m + 1], paths[1 - left]
    a = paths[left]
    b = paths[right]
    return [0] + section(a, 1, a[-1]), section(b, b[0], m) + [m + 1]


def escape_graph(m, paths):
    graph = {}
    add_path(graph, list(range(m + 2)))
    for path in paths:
        add_path(graph, path)
    # Each selected right-hand endpoint can reach u=m+1 through mark -5.
    # Each left-hand endpoint can finish through mark -6.
    add_path(graph, [m + 1, -5, -3, -4])
    add_path(graph, [-1, -2, -6, -7])
    return graph


def check_escapes():
    cases = 0
    for m in range(8):
        for order in permutations(range(1, m + 1)):
            for i in range(m + 1):
                paths = ([-1, *order[:i], -3], [-2, *order[i:], -4])
                graph = escape_graph(m, paths)
                first, second = escape_link(m, paths)
                require(set(first).isdisjoint(second), (m, paths, first, second))
                require(first[0] == 0 and second[0] in (-1, -2), paths)
                u, p = m + 1, min(first[-1], second[-1])
                require({first[-1], second[-1]} == {u, p} and p in (-3, -4), paths)
                join = section([u, -5, -3, -4], first[-1], second[-1])
                finish = section([-1, -2, -6, -7], second[0], -7)
                full = first + join[1:] + second[::-1][1:] + finish[1:]
                require(simple_path(graph, full) and {-5, -6} <= set(full), (paths, full))
                if m <= 4:
                    require(reference(graph, 0, -7, {-5, -6}) == 2, paths)
                cases += 1
    require(cases == 46233, cases)
    # One escaping segment alone can hit the only inner vertex.
    graph = escape_graph(1, ([-1, 1, -3],))
    require(reference(graph, 0, -7, {-5, -6}) == 1, "single-segment obstruction")
    print(f"Two-segment splice verified on {cases} ordered distributions.")


def opened(n, v, available):
    left = [i for i in range(1, v) if i in available]
    right = [i for i in range(v + 1, n) if i in available]
    if not left:
        return [0, *range(n - 1, v - 1, -1)]
    if not right:
        return list(range(v + 1))
    return [0, *range(n - 1, right[0] - 1, -1), n, *range(left[0], v + 1)]


def check_openings():
    cases = 0
    for n in range(3, 11):
        for v in range(1, n):
            sites = [i for i in range(1, n) if i != v]
            for states in product(range(3), repeat=len(sites)):
                marked = {i for i, t in zip(sites, states) if t >= 1}
                available = {i for i, t in zip(sites, states) if t == 2}
                graph = {}
                add_path(graph, [*range(n), 0])
                for a in available:
                    add_path(graph, [a, n])
                path = opened(n, v, available)
                require(path[0] == 0 and path[-1] == v, path)
                require(simple_path(graph, path) and available <= set(path), path)
                if n <= 7:
                    require(reference(graph, 0, v, marked) >= len(available), path)
                cases += 1
    expected = sum((n - 1) * 3 ** (n - 2) for n in range(3, 11))
    require(cases == expected, cases)
    # Opposite ends of the bare cycle already force a loss of four vertices.
    graph = {}
    add_path(graph, [*range(10), 0])
    require(reference(graph, 0, 5, set(range(10))) == 6, "bare cycle")
    for a in set(range(10)) - {0, 5}:
        add_path(graph, [a, 10])
    require(reference(graph, 0, 5, set(range(10))) == 10, "third row")
    print(f"Fixed-end opening verified on {cases} oriented marked cycles.")


def constants():
    # Stress the simultaneous thresholds. All comparisons use exact rationals.
    q, Q = 10**30, 10**40
    gamma, eps = Fraction(1, 10**12), Fraction(1, 10**16)
    l = 10**50
    alpha, xi = Fraction(1, 10**70), Fraction(1, 10**100)
    kappa, r, L, S = 10**640, 10**160, 10**320, 10**480
    gain = Fraction(1, 10**72)
    n, zeta, tau = 10**80, Fraction(1, 10**90), Fraction(1, 10**85)
    eta, R = Fraction(1, n), 1024 * n**2
    k, s = 10**1600, 10**1600 // 7
    checks = [
        3 * (Fraction(1, 2) + gamma - 13**2 * 204 * gamma)
        > 41 * 53 * 13**2 * 204 * gamma,
        (Fraction(1, 2) + gamma) * (Fraction(l, 5) - 2) > Fraction(l, 10) + 3 * eps * l,
        Q - 2 * q > 4 * q * 10**8,
        2 * (r - 1) * (S - 2 * L - 1) >= (Fraction(2, 3) - xi) * S * (3 * r - 1),
        2 * (10 * S * kappa + 10**120 * q * S + 10**240 * q * kappa) < 10**10 * kappa * S,
        (1 - Fraction(3 * S, kappa)) * (1 - Fraction(2 * r + 2 * L, S))
        - Fraction(1, 10**110) > 1 - xi,
        Fraction(5, 2) + 1 / (Fraction(1, 3) - xi) < Fraction(50, 9),
        (Fraction(1, 3) + alpha) * (2 - 10 * alpha) < Fraction(2, 3) - xi,
        Fraction(2, 3) - xi - Fraction(2, 5) * (Fraction(2, 3) + 2 * alpha)
        - Fraction(2, S) - 10 * alpha * Q > Fraction(1, 4),
        (Fraction(1, 3) - xi + alpha / 7) * (1 - xi) - alpha * 10**60 / kappa
        > Fraction(1, 3) + gain,
        xi * s + R + 1 <= zeta * s,
        (eta**2 * s**2) ** 2 > (2 * (2 * R + 1) ** 2 * 8) ** 2 * (s + 1) ** 3,
        eta * s / (4 * R + 2) > 2 + Fraction(2 * s, int(tau * s)),
        40 * tau + Fraction(144, k) < eta,
        Fraction(2, 3) + 40 * eta < (Fraction(1, 3) + gain) * (2 - xi),
    ]
    require(all(checks), [i for i, ok in enumerate(checks) if not ok])
    print(f"Checked {len(checks)} rational margins at the stated thresholds.")


if __name__ == "__main__":
    check_escapes()
    check_openings()
    constants()
