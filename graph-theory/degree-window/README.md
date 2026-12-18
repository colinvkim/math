# Ramsey numbers of lopsided trees

[Paper](paper.pdf) · [Typst source](paper.typ) · [Checks](checks/)

For bipartition sizes $k,L$ with $L\ge60k$ and $k\to\infty$, the least
increase in the degree cap $L-k$ allowing a Ramsey number above $2L-1$
is asymptotic to $\min(k,3L^{2/3})$.

The [exact rule](paper.pdf#page=2) applies to every tree with
$L\ge\max(60k,2k^2/3)$. The [calculator](checks/tree_number.py)
accepts part sizes or `--edges FILE` for a JSON array of pairs of integer
vertex labels. This example gives a maximum of 1201.

~~~sh
python3 checks/tree_number.py --parts 10 600
~~~
