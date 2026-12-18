"""Bounds on coefficients of conditional degree and codegree terms in §29."""

import json
from itertools import permutations, product
from pathlib import Path

import check_flags as cf


def tabulate(path):
    data = json.loads(path.read_text())
    cf.check(data["edge"] == [2, 1], "edge parameter")
    mult = data["multiplier"]
    cf.check(type(mult) is int and mult > 0, "multiplier")
    degree = [0] * (1 << 15)
    pair = [0] * (1 << 15)
    for t, root, marks, rows in data["rows"]:
        if not marks:
            continue
        marked = marks[0]
        labels = cf.relabel(marked + [i for i in range(6) if i not in marked])
        if len(marked) == 1:
            if t == 6:
                degree[cf.select(root, labels)] += rows
            continue
        gram = cf.matrix(rows, 1 + max(cf.flags(t)))
        factor = 1 if t == 6 else mult
        for partial, i, j in cf.extensions(t):
            pair[cf.select(root | partial, labels)] += gram[i][j] * factor
    return degree, pair


def extrema(coeffs, k):
    # Average under the stabilizer of the chosen unordered set.
    orders = [
        cf.relabel(s + t) for s, t in product(permutations(range(k)), permutations(range(k, 6)))
    ]
    seen = set()
    vals = [[], []]
    for g in range(1 << 15):
        if g in seen:
            continue
        orb = [cf.select(g, m) for m in orders]
        seen.update(orb)
        if cf.has_four_clique(g):
            continue
        vals[g & 1 if k == 2 else 0].append(sum(coeffs[h] for h in orb))
    cf.check(len(seen) == 1 << 15, "incomplete orbits")
    return len(orders), vals


def main():
    degree, pair = tabulate(Path(__file__).with_name("quad.json"))
    v, (sv, _) = extrema(degree, 1)
    p, (sn, se) = extrema(pair, 2)
    cf.check((v, p, len(sv), len(sn), len(se)) == (120, 48, 427, 492, 424), "root orbits")
    cf.check(min(sv) > 42 * 10**99, "degree minimum")
    cf.check(max(sn) < 63 * 10**105 and max(se) < 24 * 10**105, "pair maxima")
    # Compare losses on nonedges and edges to gains on degrees.
    cf.check(21 * 48 * 10**6 * 42 > 120 * (2 * 63 + 20 * 24 // 3) * 10**6, "loss budget")
    print("Degree and codegree coefficient bounds pass on 427 + 492 + 424 rooted orbits.")


if __name__ == "__main__":
    main()
