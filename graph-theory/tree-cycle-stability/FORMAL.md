# Lean verification

[Paper](paper.pdf) · [Checked statements](checks/formal.toml) · [Instructions](../../checks/)

[The degree criterion](checks/Stability.lean#L55-L65)
proves the optimal degree assertion in Theorem 2. Fix a tree of order
$n\ge3$ and $k=\max(0,N+1-m)$. A bounded deletion always leaves
red maximum degree at most $d$ exactly when deleting at most $k$
independent tree vertices leaves a star forest with maximum degree
at most $d+1$. Isolates are permitted. The verified deletion budget
is $4n-1$.

The smaller budget in the paper, the canonical exterior in Theorem 1,
the worst case at fixed part sizes and the counting results have
written proofs. Lean uses the [unbalanced classification](../tree-cycle-unbalanced/FORMAL.md)
and its dependencies.

~~~sh
python3 ../../checks/verify.py
~~~
