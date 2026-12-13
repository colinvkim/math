# Minimum degree for trees versus cliques

[Paper](paper.pdf) · [Typst source](paper.typ) · [Lean proof scope](FORMAL.md) · [Checks](checks/)

For $n,m\ge2$ and $N>(n-1)(m-1)$, put $q=\lceil N/(m-1)\rceil$ and $k=\lfloor(q-1)/(n-1)\rfloor$. The least minimum degree forcing a red $P_n$ or a blue $K_m$ is

$$
N-q+\lfloor q/(k+1)\rfloor .
$$

For double stars the threshold reduces to a one-block embedding problem.
