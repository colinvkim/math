# Lean verification

[Paper](paper.pdf) · [Checked statements](checks/formal.toml) · [Instructions](../../checks/)

The graph arguments are written. The Lean results check the following
steps with the combinatorial data supplied as hypotheses.

* [Amplifier](checks/Amplifier.lean#L130) proves that every rational ratio above $2/5$ fails for some chain length in the four-state model of §§2–3. The correspondence with graph cycles is proved in the paper.
* [Detour](checks/Amplifier/Detour.lean) proves inequalities for abstract path profiles, contact intervals and incidence counts. These are intermediate bounds for the finite-connectivity estimates.
* [Half](checks/Amplifier/Half.lean#L269) checks score comparisons and the arithmetic of the asymptotic half bound.
* [Strict](checks/Amplifier/Strict.lean#L216) checks the final inequalities for a strict gain above half and their dependence on the input counts.

The proposed intersection lower bound of $k$ vertices remains open here.

~~~sh
python3 ../../checks/verify.py
~~~
