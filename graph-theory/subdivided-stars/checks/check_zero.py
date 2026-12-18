"""Independent finite tests for inequalities (32)–(36). Proofs use no enumeration."""

from math import gcd


def check():
    pairs = quadruples = tests = 0
    equalities = set()
    for z in range(3, 421):
        for r in range(1, (z + 1) // 2):
            d = z - 2 * r
            best = max((d * (z - i) - i * i + gcd(z, i) ** 2) // z for i in range(r + 1, z + 1))
            C = z * z + d * (z - r) - r * r - z * (1 + best)
            E = C - z * z
            if E > min(z - 1, r * r):
                raise ValueError(("32", z, r))
            if 5 * r >= 2 * z:
                if C >= z * z - gcd(z, r) ** 2:
                    raise ValueError(("range", z, r))
                continue
            pairs += 1
            if E > r * ((z + 1) // 2 - r):
                raise ValueError(("35", z, r))
            if E == r * ((z + 1) // 2 - r):
                equalities.add((z, r))
            if z > 54:
                continue
            for x in range((z + 1) // 2):
                # U <= (z-x) W in the first inequality of (33).
                upper = z - x + (E - x * r) // z if x else 0
                for D in range(x, upper + 1):
                    R = r + D
                    W = z + R
                    A = min(R, z - x)
                    need = max(
                        z * W + D * (z - x) - C,
                        (3 * z * W - R * W - 2 * C + 2) // 3,
                    )
                    if need > A * W:
                        continue
                    quadruples += 1
                    for a in range(A + 1):
                        if a * W < need:
                            continue
                        for b in range(min(a, z - a) + 1):
                            tests += 1
                            # Pad with zeroes. Every weight after b is <=c by (34).
                            c = min(b, max(x, z - a - b))
                            if a * a + b * b + c * (W - a - b) >= need:
                                raise ValueError(("36", z, r, x, D, a, b))
    if equalities - {(7, 2), (11, 3)}:
        raise ValueError(equalities)
    return pairs, quadruples, tests, sorted(equalities)


if __name__ == "__main__":
    print("Pairs, quadruples, upper bounds and ties", *check())
