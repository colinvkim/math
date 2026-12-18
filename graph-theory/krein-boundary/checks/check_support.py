"""Check the affine supporting bound in §8 over the full intervals.

The variables t and k are independent. All univariate tests use QQ[t].
For each fixed t the strip tests use polynomials in k, multiplying by a
positive denominator on the given strip before testing its coefficients.
"""

from math import comb

from sympy import QQ


def coefficients(poly, lo, hi):
    """Coefficients of (1+u)^m poly((lo+hi*u)/(1+u))."""
    n = poly.degree()
    for j in range(n + 1):
        yield sum(
            a * comb(i, h) * comb(n-i, j-h) * lo**(i-h) * hi**h
            for (i,), a in poly.items() for h in range(min(j, i) + 1)
        )


def positive(value, span):
    """Test numerator and denominator with the same orientation."""
    lo, hi = span
    if not value:
        raise ValueError("identically zero")
    sign = 1 if value.denom(lo) > 0 else -1
    for poly in value.numer, value.denom:
        for term in coefficients(poly, lo, hi):
            if sign * term <= 0:
                raise ValueError(f"coefficient failure on {span} for {value}")


def main():
    field = QQ.frac_field("t")
    t, = field.gens
    k, = field.poly_ring("k").gens
    left, cut, right = QQ(181, 39), QQ(5), QQ(27, 5)
    span = (left, cut)
    change = (39*t-181)/(10*(39*t*t-47*t-86))
    d = QQ(11, 50) + change
    c = (47*d - 8)/39
    r = QQ(1, 50) - t*change
    ell, h = c+r, d-c
    w = d*d - (1-d)*c
    if w != r*ell or r.numer(cut)*r.denom(cut) <= 0 or r.numer(right)*r.denom(right) >= 0:
        raise ValueError("parameterization")
    e = w/(d+c)
    a = c-d*d+r*d
    b = d*d+r*(1-d)
    upper = d*(1-d+r)
    slope = upper**2 + a*upper + a**2
    g = 3*b**2/ell
    gain = upper + 2*a - g
    base = slope-3*b**2-g*d
    main_term = (1-d)*a**3 - d*b**3 + slope*w
    loss = (2*d+c-e)*(slope-g*d) - a**3 - b**3 + g*w
    common = [
        d.diff(t), -r.diff(t), d-2*r, h, ell, a, b, 2*d*(d-r)-c-(d-r)*e,
        slope-g*d, gain, loss, d*slope-upper**3-b**3,
    ]
    for s in common:
        positive(s, span)
        positive(s, (cut, right))
    positive(-main_term/change, span)
    positive(-main_term, (cut, right))
    positive(-main_term+base*w, (cut, right))
    print("core signs per interval", len(common), "strict losses", 1, 2)

    matrix, cutoff = 3*b-r, 6*b-3*r
    omega = 1 - (w+c*d/2)/(d*(d+c))
    beta = 3*(h+2*a-r)/ell
    rho = (matrix*(d-r)**2/d - 2*a*d)/ell - ell*beta/120
    gamma = 11*a**2/(4*ell)
    scalar = [
        r, cutoff/3-2*r, d-r-cutoff/3, 2*a-r, h-gain, gain,
        h*gain-5*beta*w/6, ell-3*r, h-3*r-3*r*(h-gain+2*a-r)/ell,
        omega, 2*omega*matrix*(d-r)-ell**2*beta,
    ]
    for s in scalar:
        positive(s, span)
    print("triangle estimates", len(scalar))
    # X/Y = phi(k)/k, with continuous extension to k=0.
    strips = [
        (0, r, 1, 1, cutoff-3*k),
        (r, 2*r, r, k, cutoff-3*k),
        (2*r, cutoff/3, r, k, cutoff-3*k),
        (cutoff/3, d-r, r, k, 0),
        (d-r, d, d-k, d-r, 0),
    ]
    for j, (lo, hi, x, y, part) in enumerate(strips, 1):
        first = (
            y*(base + (g+3*b)*k - k**2 + r*(cutoff-3*k-part) - r*k*part/ell)
            + x*(beta*w + gamma*(d-e-k)) - QQ(3, 8)*r*(y-x)
        )
        second = QQ(3, 5)*(y-x) + (part-ell*beta)*y + (rho-QQ(1, 25))*x
        for poly in (first, second):
            for term in coefficients(poly, lo, hi):
                positive(term, span)
        print("strip", j, "coefficients", first.degree()+1, second.degree()+1)


if __name__ == "__main__":
    main()
