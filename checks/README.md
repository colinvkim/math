# Verification

## Lean

Use Lean 4.28.0 and Python 3.11 or later. Keep the sibling projects in
place. From the directory containing a paper and `lakefile.toml`, run

~~~sh
python3 ../../checks/verify.py
~~~

The first build may fetch the dependencies pinned in `lake-manifest.json`.
To speed it up in projects that use Mathlib, fetch the relevant cache first.

~~~sh
lake exe cache get $(find ../*/checks -name '*.lean' -exec awk '/^import Mathlib[.]/ {print $2}' {} + | sort -u)
~~~

[The verifier](verify.py) builds every local Lean module with `--rehash --wfail`,
checks the named theorems in `checks/formal.toml`, then runs
[an inventory](Audit.lean) of all local declarations, including private ones.
Both checks allow only `propext`, `Classical.choice` and `Quot.sound`.
The final step replays the entry module with `leanchecker --fresh`.
Each paper’s `FORMAL.md` states which claims these declarations prove.

For a second kernel check, put
[lean4export](https://github.com/leanprover/lean4export/tree/d065b0009aed0520e9e99752847a33b337661690)
and [nanoda_bin](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25)
on `PATH` and add `--nanoda`. This checks the named theorems and their
dependencies. The [tree–cycle project](../graph-theory/tree-cycle-ramsey/FORMAL.md)
credits the external proofs used in the Ramsey results.

## Replay counts

The [export digests](exports.sha256) correspond to Lean 4.28.0 and nanoda
0.4.33. Local counts cover the full project. The nanoda column includes
dependencies shared between projects.

| Project | Named results | Modules | Local declarations | Local theorems | Nanoda |
| --- | ---: | ---: | ---: | ---: | ---: |
| [TreeCycle](../graph-theory/tree-cycle-ramsey/FORMAL.md) | 17 | 21 | 538 | 484 | 13481 |
| [Critical](../graph-theory/tree-cycle-critical/FORMAL.md) | 28 | 25 | 402 | 392 | 14062 |
| [Unbalanced](../graph-theory/tree-cycle-unbalanced/FORMAL.md) | 51 | 32 | 414 | 365 | 13865 |
| [Stability](../graph-theory/tree-cycle-stability/FORMAL.md) | 22 | 7 | 81 | 65 | 13244 |
| [HostDegree](../graph-theory/host-degree/FORMAL.md) | 21 | 14 | 435 | 336 | 11165 |
| [BistarStar](../graph-theory/bistar-star/FORMAL.md) | 14 | 10 | 242 | 193 | 7528 |
| [Boundary](../graph-theory/double-star-boundary/FORMAL.md) | 44 | 16 | 490 | 370 | 9003 |
| [Jung](../graph-theory/jung-circumference/FORMAL.md) | 24 | 11 | 502 | 351 | 3586 |
| [Amplifier](../graph-theory/longest-intersections/FORMAL.md) | 38 | 4 | 402 | 257 | 2985 |
| [Labels](../graph-theory/bondy-locke/FORMAL.md) | 16 | 10 | 296 | 196 | 6405 |

## Finite checks

Run individual `checks/check_*.py` files with Python, with assertions enabled.
The [requirements](requirements.txt) give the tested versions.
In particular, the [bistar bounds](../graph-theory/bistar-star/) use exact
integer certificates. Each paper states which computations its arguments need.

The [double-star proof](../graph-theory/double-star-boundary/FORMAL.md)
has explicit finite hypotheses. Run both integer checks there to verify
the certificate independently of Lean. The second uses a C++17 compiler.

## Papers

Run the following from a paper directory with the Python package
`typst==0.15.2`. Only bundled fonts are needed.

~~~sh
python3 -c 'import typst; typst.compile("paper.typ", output="paper.pdf", ignore_system_fonts=True, timestamp=0)'
~~~
