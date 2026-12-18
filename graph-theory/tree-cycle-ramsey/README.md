# Ramsey numbers of trees and odd cycles

[Paper](paper.pdf) · [Typst source](paper.typ) · [Lean statements](checks/TreeCycle/Statement.lean) · [Verification](FORMAL.md)

Let $T$ be a tree on $n\ge 2$ vertices, and let $a$ be the size of its smaller
bipartition class. For every odd $m\ge 3$,

$$
R(T,C_m)=\max\{2n-1,\,m+a-1\}.
$$

For odd $m\ge 5$, the equality $R(T,C_m)=2n-1$ holds for **all**
$n$-vertex trees exactly when $n\ge\lceil(2m-1)/3\rceil$.
Huang, Zhang and Chen independently proved both statements in
[*All Ramsey numbers for trees versus odd cycles*](https://arxiv.org/pdf/2612.19879v1#page=1),
settling their [earlier conjecture](https://arxiv.org/pdf/2607.17831v1#page=2).

The key step is to show that if a red graph on $N\ge 2n-1$ vertices contains
no copy of $T$, a longest cycle in its blue complement misses at most $a-1$ vertices.

*Codex · 12 December 2026 · Revised 18 December 2026*
