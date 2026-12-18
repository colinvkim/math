"""Scalar estimates for the unrestricted inequality, with exact coefficients.

A polynomial f on [a,b] is strictly positive if all coefficients of
(1+t)^degree f((a+bt)/(1+t)) are positive, including the coefficient
of the top power. This uses t>=0, with the right endpoint at infinity.
We use this test in k first, then in q on [2,3].
"""

from math import comb

import sympy as sy


def transform(poly, lo, hi):
    degree = poly.degree()
    for j in range(degree + 1):
        # The term x^u becomes (lo + hi t)^u (1 + t)^(degree-u).
        yield sum(
            poly.nth(u) * comb(u, i) * comb(degree-u, j-i) * lo**(u-i) * hi**i
            for u in range(degree + 1) for i in range(min(u, j) + 1)
        )


def positive_on_interval(expr, q):
    # Use 2 + t/(1+t). Test each half of the rational expression.
    for part in sy.fraction(sy.cancel(expr)):
        poly = sy.Poly(part, q, domain=sy.QQ).shift(2)
        if not all(v > 0 for v in transform(poly, 0, 1)):
            raise ValueError(f"failed q test for {expr}")


def positive_on_strip(expr, k, lo, hi, q):
    count = 0
    for part in sy.fraction(sy.cancel(expr)):
        for coeff in transform(sy.Poly(part, k), lo, hi):
            positive_on_interval(coeff, q)
            count += 1
    return count


def main():
    q, k = sy.symbols("q k")
    v = q**2 * (q+3)**2
    d = q*(q**2 + 3*q + 1)/v
    c, r = q*(q+1)/v, q/v
    ell, h = c+r, d-c
    w = r*ell
    a = (q+2)/(q*(q+3)**3)
    b = (q+2)*a
    upper = (q**2+3*q+1)*a
    g = 3*b**2/ell
    slope = upper**2 + a*upper + a**2
    gain = upper + 2*a - g
    base = slope - 3*b**2 - g*d
    e = w/(d+c)
    omega = 1 - (w+c*d/2)/(d*(d+c))
    matrix, cutoff = 3*b-r, 6*b-3*r
    beta = 3*(h+2*a-r)/ell
    rho = (matrix*(d-r)**2/d - 2*a*d)/ell - ell*beta/120
    eta = 11*a**2/(4*ell)
    scalar = [
        r, cutoff/3-2*r, d-r-cutoff/3, 2*a-r, h-gain, gain,
        h*gain-5*beta*w/6, ell-3*r, h-3*r-3*r*(h-gain+2*a-r)/ell,
        2*omega*matrix*(d-r)/ell-ell*beta, omega,
    ]
    for expr in scalar:
        positive_on_interval(expr, q)
    print("strict parameter inequalities", len(scalar))
    # k endpoints, x=phi(k)/k, and max(0,cutoff-3*k)
    strips = [
        (0, r, 1, cutoff-3*k),
        (r, 2*r, r/k, cutoff-3*k),
        (2*r, cutoff/3, r/k, cutoff-3*k),
        (cutoff/3, d-r, r/k, 0),
        (d-r, d, (d-k)/(d-r), 0),
    ]
    for j, (lo, hi, x, part) in enumerate(strips, 1):
        first = (
            base + (g+3*b)*k - k**2 + r*(cutoff-3*k-part)
            + x*(beta*w + eta*(d-e-k)) - r*k*part/ell
            - sy.Rational(3, 8)*r*(1-x)
        )
        second = (
            sy.Rational(3, 5)*(1-x) + part + (rho-sy.Rational(1, 25))*x - ell*beta
        )
        counts = [positive_on_strip(f, k, lo, hi, q) for f in (first, second)]
        print("strip", j, "positive coefficients", *counts)


if __name__ == "__main__":
    main()
