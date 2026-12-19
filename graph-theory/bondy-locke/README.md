# Beyond two thirds of a path in a highly connected graph

[Paper](paper.pdf) · [Typst source](paper.typ) · [Lean proof scope](FORMAL.md) · [Checks](checks/)

At sufficiently high vertex connectivity, every path with distinct endpoints admits a list of cycles through both endpoints covering each edge of the path in more than $2/3+10^{-30}$ of the list. For a prescribed nonnegative weighting of positive total, one cycle retains more than $2/3+2\cdot10^{-30}$ of the weight.

[Theorem 10](paper.pdf#page=22) gives a second estimate. In a
$k$-connected graph with $k\ge3$, a cycle through both ends of an
$n$-edge path retains at least $(1-10^4\sqrt n/k)W$ of the path's
nonnegative edge weight $W>0$. The retained fraction tends to one for
$n=o(k^2)$. The conjectured limit for unrestricted path lengths remains open.
