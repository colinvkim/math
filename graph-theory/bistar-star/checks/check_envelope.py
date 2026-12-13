"""Exact finite part of the strongly regular template bound.

No catalogue of graphs is assumed. The loop discards parameter sets
only by necessary conditions proved in ENVELOPE.md.
"""

from fractions import Fraction as Q
from math import gcd, isqrt

SCHLAEFLI = (27, 10, 1, 5)
PENTAGON = (5, 2, 0, 1)
KNESER = (21, 10, 3, 6)


def candidates():
    for v in range(5, 820):
        for k in range(2, (v - 1) // 2 + 1):
            step = k // gcd(k, v - 1)
            for m in range(step, k, step):
                if 25 * max(k, v * m - k * k) < v * v:
                    continue
                lam = k - 1 - (v - k - 1) * m // k
                if lam < 0:
                    continue
                b = m - lam
                disc = b * b + 4 * (k - m)
                diff = (v - 1) * b - 2 * k
                root = isqrt(disc)
                if diff and (root * root != disc or diff % root != 0):
                    continue
                twice = v - 1 - diff // root
                if twice % 2 or not 0 < twice < 2 * (v - 1):
                    continue
                g = twice // 2
                if 2 * v > g * (g + 3):
                    continue
                yield v, k, lam, m


def common(s, d):
    v, k, _, m = s
    p = (d * v - k) / (v - 1 - k)
    return (m + 2 * (k - m) * p + (v - 2 - 2 * k + m) * p**2) / v


def compare(s, ref, left, right):
    """Check ref(d) - s(d) at both endpoints and any interior minimum."""
    left = max(left, Q(s[1], s[0]))
    if left >= right:
        return
    def gap(d):
        return common(ref, d) - common(s, d)

    a = (gap(Q(1)) + gap(Q(-1))) / 2 - gap(Q(0))
    b = (gap(Q(1)) - gap(Q(-1))) / 2
    tests = [left, right]
    if a > 0 and left < -b / (2 * a) < right:
        tests.append(-b / (2 * a))
    for d in tests:
        if gap(d) < 0:
            raise ValueError((s, ref, d, gap(d)))


def verify():
    found = list(candidates())
    if not all(s in found for s in (SCHLAEFLI, PENTAGON, KNESER)):
        raise ValueError("missing example")
    print("surviving parameter sets", len(found))
    for s in found:
        print(*s)
        compare(s, SCHLAEFLI, Q(10, 27), Q(2, 5))
        if s != SCHLAEFLI:
            compare(s, PENTAGON, Q(2, 5), Q(10, 21))
        compare(s, KNESER, Q(10, 21), Q(1, 2))
    print("quadratic bounds verified")


if __name__ == "__main__":
    verify()
