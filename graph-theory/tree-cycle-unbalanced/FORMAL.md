# Lean verification

[Paper](paper.pdf) · [Checked statements](checks/formal.toml) · [Instructions](../../checks/)

The [classification](checks/Unbalanced/Classification.lean#L92)
gives both the least forcing order and all critical colorings for part
sizes $1\le a<b$ and $m\ge a+2b$. In the split case $a=1$ the same
coloring already belongs to the block case.

* The initial test places a nonempty subset of the tree in the exterior, then embeds the nonisolated remainder in the block.
* [The smaller list](checks/Unbalanced/Marked.lean#L119) gives the equivalent test with stars and at most one marked component of radius two.
* The [capacity test](checks/Unbalanced/Capacity.lean#L87) and [subdivision test](checks/Unbalanced/Subdivided.lean#L121) cover two special shapes. The former quantifies over the center preimage. Prescribed images require a separate written argument.
* The [packing and degree bounds](checks/Unbalanced/Bound.lean) address the threshold in Theorem 2. The enumeration of bounded cores and the full extension argument have written proofs.

The dependencies are [critical colorings](../tree-cycle-critical/FORMAL.md) and the [tree–cycle formula](../tree-cycle-ramsey/FORMAL.md).

~~~sh
python3 ../../checks/verify.py
~~~
