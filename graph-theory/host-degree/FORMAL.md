# Lean verification

[Paper](paper.pdf) · [Checked statements](checks/formal.toml) · [Instructions](../../checks/)

The [path threshold](checks/HostDegree/Exact.lean#L104)
gives the least sufficient degree for every $n,m\ge2$ and
$N>(n-1)(m-1)$. The two colors form disjoint graphs covering the
host edges. Missing pairs have neither color.

* [The six-vertex example](checks/HostDegree/Failure.lean#L85) supplies the obstruction for every $m\ge2$. Its relation to the two proposed parity conventions is explained in §1.
* [Transfer](checks/HostDegree/Transfer.lean#L96) assumes a forcing threshold and a lower example on one block, and a sufficient degree condition with a high-degree vertex. The hypotheses include $k\ge2$ or $5(h-w)\le q$.
* [The path proof](checks/HostDegree/Paths.lean) uses [rotation](../tree-cycle-ramsey/checks/TreeCycle/Rotation.lean) from the tree–cycle project.

The unconditional application to double stars in Theorem B and the
multicolor consequences have written proofs.

~~~sh
python3 ../../checks/verify.py
~~~
