# Lean verification

[Paper](paper.pdf) · [Checked statements](checks/formal.toml) · [Instructions](../../checks/)

[The main module](checks/BistarStar.lean#L34-L63) states the
least forcing order, the lower bound and the equivalence
$R_n=2n+1\iff n\in\{4,5,6\}$ for $n\ge4$.
The [copy definitions](checks/BistarStar/Copies.lean) use ordinary
subgraphs. Each bistar center has $n-1$ pendant neighbors.

The eight-vertex case uses kernel reduction in
[the finite test](checks/BistarStar/Finite.lean).
The [tree–cycle project](../tree-cycle-ramsey/FORMAL.md) is a Lake dependency.
The limiting ratio is a separate written argument. See the
[certificate](checks/check_star.py) and the [additional checks](../double-star-boundary/checks/)
for §§14–15.

~~~sh
python3 ../../checks/verify.py
~~~
