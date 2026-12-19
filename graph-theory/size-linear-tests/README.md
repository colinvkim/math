# A four-thirds clique test for Ramsey size linearity

[Paper](paper.pdf) · [Typst source](paper.typ) · [Exponent check](checks/check_exponents.py)

For a fixed graph $G$, the bound $R(G,K_t)=O(t^{4/3})$ implies
$R(G,H)=O(e(H))$ for every graph $H$ with at least one edge and no
isolated vertices. [Erdős problem 568](https://www.erdosproblems.com/568)
asks whether a quadratic clique bound suffices.

The proof uses an [ordering for graphs of maximum average degree below
$8/3$](paper.pdf#page=2) and a [count of overlapping neighborhoods](paper.pdf#page=5).
Run `python3 checks/check_exponents.py` to check the numerical inequalities
in §§3–6 using exact fractions.
