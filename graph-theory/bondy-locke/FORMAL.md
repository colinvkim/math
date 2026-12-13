# Lean verification

[Paper](paper.pdf) · [Checked statements](checks/formal.toml) · [Instructions](../../checks/)

[The scheduling theorem](checks/Labels/Scales.lean#L130) controls
an integer sequence. [Vertex Menger](checks/Labels/Paths.lean#L93)
and [both linkages](checks/Labels.lean#L28) provide the two path
families used in the argument. [The final estimate](checks/Labels.lean#L50)
is conditional on the specified counts.

The ear ordering, the assignment of weights, the transverse gain
the construction of a cycle and the weighted results of Theorem 6
and Corollary 9 have written proofs.
[The finite test](checks/check_cover.py) builds routes for small
ear families and checks a forbidden change of labels.

~~~sh
python3 ../../checks/verify.py
~~~
