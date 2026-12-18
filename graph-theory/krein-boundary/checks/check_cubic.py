"""Exact substitutions for §1 and the two tests in §7."""

from fractions import Fraction as F

import sympy as sy


def require(ok, message):
    if not ok:
        raise ValueError(message)


def cubic(d, c):
    return c**3 + (3*d - 4)*c**2 + (5*d - 1)*c - 4*d**3 + d**2


def parameters(d, c, r):
    w = d**2 - (1-d)*c
    ell = c+r
    a = c - d**2 + r*d
    b = d**2 + r*(1-d)
    u = d*(1-d+r)
    slope = u**2 + u*a + a**2
    g = 3*b**2/ell
    residual = (1-d)*a**3 - d*b**3 + slope*w
    return w, ell, a, b, u, slope, g, residual


def verify_polynomials():
    q, z = sy.symbols("q z")
    v = q**2 * (q+3)**2
    d = q*(q**2 + 3*q + 1)/v
    c, r = q*(q+1)/v, q/v
    w, ell, a, b, u, slope, g, residual = parameters(d, c, r)
    e = w/(d+c)
    penalty = (2*d+c-e)*(slope-g*d) - a**3 - b**3 + g*w
    identities = (
        cubic(d, c), w-r*ell, w*v-(d-c), residual, a+b-ell,
        a+d-c-u, d-b+r-u, c-d*c/ell + (d-r)*d**2/ell-a,
        u + 2*a - g - (q+2)*(1-3*d)/(q+3)**2,
        u - d*v*ell*(ell+r), sy.diff(d, q)+(q**3+3*q**2+3*q+3)/(q**2*(q+3)**3),
        a-(q+2)/(q*(q+3)**3), b-(q+2)*a, u-(q**2+3*q+1)*a,
    )
    for expr in identities:
        require(sy.cancel(expr) == 0, str(expr))
    first, second = sy.Rational(4, 5), sy.Rational(20, 7)
    require(d.subs(q, first) > sy.Rational(1, 3), "domain")
    require(d.subs(q, 2) == sy.Rational(11, 50), "triangle-free endpoint")
    require(d.subs(q, second) == sy.Rational(6083, 33620), "general endpoint")
    groups = [
        (first, [c-d*d, d*d/(1-d)-c, d-2*r, b-r, w]),
        (2, [2*d*(d-r)-c-(d-r)*e, slope-g*d, penalty]),
        (second, [slope-3*b*b-g*d, d*slope-u**3-b**3]),
    ]
    for start, expressions in groups:
        for expr in expressions:
            for factor in sy.fraction(sy.cancel(expr)):
                coeffs = sy.Poly(factor.subs(q, z+start), z).all_coeffs()
                require(all(t > 0 for t in coeffs), str((start, expr, coeffs)))
    print("cubic identities", len(identities), "positive rational functions",
          sum(len(group) for _, group in groups))


# Each row gives density, test r, displayed upper bound, floor, minimum
# margin and (only for the rank test) the eigenvalue cutoff.
TWINS = [
    (F(16, 77), "0.016498", "0.0530545", 7, "2e-9"),
    (F(5, 28), "0.009784", "0.0382478", 11, "6e-10"),
    (F(7, 50), "0.004229", "0.0226585", 23, "1e-10"),
    (F(57, 3250), "0.000005688761", "0.0003130868819347", 2973, "1e-19"),
]
RANK = [
    (F(16, 77), "0.016507", "0.0530535", 28, "2e-9", "0.374"),
    (F(5, 28), "0.009816", "0.0382456", 53, "5e-10", "0.696"),
    (F(7, 50), "0.004239", "0.02265812", 144, "1e-10", "0.770"),
    (F(57, 3250), "0.00000568884", "0.00031308688191", 166593, "3e-18", "0.490"),
]


def verify_row(d, test, display, integer, margin, cutoff=None):
    r, target = F(test), F(display)
    c = (d*d-r*r)/(1-d+r)
    w, ell, a, b, u, _, g, residual = parameters(d, c, r)
    require(0 < 2*r <= d <= F(1, 3) and w == r*ell > 0, "domain")
    require(d*d < c < target < d*d/(1-d) and cubic(d, target) > 0, "cubic")
    require(r <= b and u+2*a-g > 0, "secant")
    if cutoff is None:
        h = d-c
        cap = w/h
        t = c % cap
        require(0 < cap < 1-d and c//cap == integer, "class size")
        gap = h*c*(1-d-cap)*t*(cap-t)/(d*d+t*h)
        kind = "twins"
    else:
        mass = ell*(ell+r)
        s = F(cutoff)
        rank = u/mass
        alpha = rank-integer
        require(0 < s < 1 and 0 <= alpha < 1, "spectral cutoff")
        gap = mass*ell**2 * min(alpha*(1-s),
                                (1-alpha)*s**2*(r+ell*s)/((ell+r)*(1+s)+ell*s**2))
        kind = "rank"
    require(gap*(u+2*a-g) - residual > F(margin) > 0, "insufficient margin")
    print(kind, str(d), "<", display, "exclusion margin >", margin)


if __name__ == "__main__":
    verify_polynomials()
    for row in TWINS + RANK:
        verify_row(*row)
