"""Exact parameter and interval checks for §22."""

from fractions import Fraction as Q
from math import gcd, isqrt

D, C = Q(10, 21), Q(2, 7)


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def large():
    """Enclose b=k/v on each interval of width 1/10000."""
    best = Q(0)
    for i in range(4762):
        lo, hi = Q(i, 10000), Q(i + 1, 10000)
        p = (D - lo) / (1 - lo - Q(1, 820))
        m = min(hi * hi / (1 - hi), hi * hi + Q(1, 25))
        # 1-2*b+mu/v is nonnegative and at most 1-2*lo+m.
        require(0 < p < Q(1, 2) and m < hi, (lo, hi))
        same = hi + (1 - lo) * p * p
        other = m + 2 * (hi - m) * p + (1 - 2 * lo + m) * p * p / (1 - p)
        best = max(best, min(same, other))
    require(best < C, best)
    print("large intervals", 4762, "worst bound", best)


def parameters():
    for v in range(2, 820):
        for k in range(1, 10 * v // 21 + 1):
            step = k // gcd(v - 1, k)
            for mu in range(0, k, step):
                lam = k - 1 - (v - k - 1) * mu // k
                if lam < 0:
                    continue
                b = mu - lam
                disc = b * b + 4 * (k - mu)
                diff = (v - 1) * b - 2 * k
                root = isqrt(disc)
                if diff and (root * root != disc or diff % root):
                    continue
                twice = v - 1 - diff // root
                if twice % 2 or not 0 < twice < 2 * (v - 1):
                    continue
                g = twice // 2
                if mu and 2 * v > g * (g + 3):
                    continue
                yield v, k, lam, mu


def empty():
    require(5 * D * D < 4 * C, "edgeless, v >= 5")
    for v in (2, 3):
        require((v - 2) * v * D / (v - 1) < v * C, "edgeless, v <= 3")
    p = 4 * D / 3
    eps = 3 * p * p - 4 * C
    gap = 4 * C - 2 * p * p - eps / (2 * p)
    require(eps > 0 and gap > 0 and gap * gap > 2 * eps / (16 * (1 - p) ** 2), "edgeless, v=4")
    print("edgeless test at 4", p, eps, gap)


def small():
    cases = 0
    left = []
    for v, k, lam, mu in parameters():
        cases += 1
        others = v - 1 - k
        p = (v * D - k) / others
        h = v - 2 - 2 * k + mu
        same = k + others * p * p
        other = mu + 2 * (k - mu) * p + h * p * p / (1 - p)
        require(h >= 0 and 0 <= p < Q(1, 2), (v, k, mu, p))
        if min(same, other) >= v * C:
            left.append((v, k, lam, mu))
    print("small parameters", cases, "surviving", left)
    require(left == [(6, 1, 0, 0), (8, 1, 0, 0), (21, 10, 3, 6)], left)
    for v in [6, 8]:
        p = (v * D - 1) / (v - 2)
        h = v - 4
        eps = 1 + (v - 2) * p * p - v * C
        gap = v * C - 2 * p - h * p * p
        difference = gap * gap - p * p * h * eps / (1 - p)
        require(eps >= 0 and gap > 0 and difference > 0, (v, eps, gap, difference))
        print("matching", v, "cap", p, "slack", eps, "gap", gap, "squared margin", difference)


if __name__ == "__main__":
    large()
    small()
    empty()
