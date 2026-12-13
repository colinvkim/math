# Lean verification

[Paper](paper.pdf) · [Checked statements](checks/formal.toml) · [Instructions](../../checks/)

Lean checks the simultaneous choice and counting in
[Options](checks/Jung/Options.lean#L88), the marked label estimates
given the input inequality, and the conditional contradiction in
[Chain](checks/Jung/Chain.lean#L157). The graph theorem uses written
arguments for fan switching, the marked-vertex inequality and the
construction of routes.

[The exterior tests](checks/check_exteriors.py) and
[the option tests](checks/check_options.py) compare the estimates
with finite instances. They supply no hypotheses to Lean.

~~~sh
python3 ../../checks/verify.py
~~~
