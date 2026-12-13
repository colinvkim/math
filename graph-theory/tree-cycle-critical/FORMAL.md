# Lean verification

[Paper](paper.pdf) · [Checked statements](checks/formal.toml) · [Instructions](../../checks/)

Lean proves all three main statements for ordinary graph copies.
On a labelled vertex set the graph is blue and its complement is red.
Graph isomorphisms preserve both colors.

* [Uniqueness](checks/Critical/Uniqueness.lean#L53) gives the equivalence for odd cycles, including the single-edge tree.
* [Rigidity](checks/Critical/Rigidity.lean#L19) identifies the complete bipartite blue graph below the tie. [The next theorem](checks/Critical/Rigidity.lean#L54) gives the even boundary.
* [Balanced trees](checks/Critical/Balanced.lean#L37) includes the additional split at an odd tie. The condition on exterior paths says that each exterior component has at most one contact in the clique.

The proof uses the [tree–cycle project](../tree-cycle-ramsey/FORMAL.md), including its two credited density bounds.

~~~sh
python3 ../../checks/verify.py
~~~
