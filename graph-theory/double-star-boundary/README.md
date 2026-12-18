# Double stars at the two-to-one boundary

[Paper](paper.pdf) · [Typst source](paper.typ) · [Lean proof scope](FORMAL.md) · [Checks](checks/)

Let $S(n,m)$ have two adjacent centers with $n,m$ private leaves.
For $m=5a+s$ and $0\le s<5$, the diagonal Ramsey number for all
sufficiently large $m$ is

$$
R(S(2m,m))=21a+(1,4,8,12,17)_s.
$$

This answers [Norin, Sun and Zhao, Question 5.1](https://arxiv.org/pdf/1605.03612v1#page=11).
The [weighted equality case](paper.pdf#page=6) forces a blowup of
$KG(7,2)$. The [stability argument](paper.pdf#page=12) gives the
[integer corrections](paper.pdf#page=15) used for [all trees with parts in ratio two](../two-part-trees/).

[Lean](FORMAL.md) proves the finite bounds and classification under
explicit hypotheses checked by two integer programs. The eventual
formula above also uses a written proof. To check the certificate here, run

~~~sh
python3 checks/check_boundary.py
python3 checks/census.py checks/boundary.json.gz
~~~

The [bistar–star paper](../bistar-star/paper.pdf#page=16) also uses
the [polar construction](checks/check_polar.py) and the [seven-vertex
test](checks/check_flags.py) with [half.json](checks/half.json).

~~~sh
python3 checks/check_polar.py
python3 checks/check_flags.py
python3 checks/check_seven.py
~~~
