# A local proof of Jung’s circumference bound

[Paper](paper.pdf) · [Typst source](paper.typ) · [Lean proof scope](FORMAL.md) · [Checks](checks/)

Let $H$ be a component outside a cycle $C$. Suppose no detour through $H$ lengthens $C$, every vertex of $H$ has a $k$-fan to $C$, and $H$ contains a path on at least $k-1$ vertices. For $k\ge2$,

$$
|C|\ge k(\delta-k+2),\qquad \delta=\min_{v\in H} d_G(v).
$$

This answers [Ma, Ning and Zhao, Problem 1](https://arxiv.org/pdf/2606.03696v1#page=18). The paper distinguishes the local question from Jung’s earlier announcement for globally longest cycles.
