# Checking the proof

From `graph-theory/tree-cycle-ramsey/`, use [Lean](https://lean-lang.org/install/) 4.28.0 and Python 3.11 or later.

~~~sh
lake exe cache get $(awk '/^import Mathlib[.]/ {print $2}' \
  checks/TreeCycle/*.lean checks/TreeCycle/External/*.lean | sort -u)
python3 checks/verify.py
~~~

[verify.py](checks/verify.py) builds `TreeCycle`, checks the axioms of
[17 theorems](checks/formal.toml), [audits](../../checks/Audit.lean) all 538 declarations
in 21 local modules and runs `lake env leanchecker --fresh TreeCycle`.
Only `propext`, `Classical.choice` and `Quot.sound` occur. For a Lean-only build,
run `lake --rehash --wfail build TreeCycle`.

## From the paper to Lean

[Statement.lean](checks/TreeCycle/Statement.lean) states the conjecture and the
odd-cycle formula in Mathlib terms. `B` is blue, `Bᶜ` is red, and `IsLeast`
includes minimality. [Graphs.lean](checks/TreeCycle/Graphs.lean) expresses
both alternatives as graph copies.

| [Paper](paper.pdf) | Lean |
| --- | --- |
| §1. Exact values and sharp threshold | [Exact](checks/TreeCycle/Exact.lean), [Lower](checks/TreeCycle/Lower.lean) |
| §2. Longest cycle | [Reduction](checks/TreeCycle/Reduction.lean) |
| §3. The two cuts | [Rotation](checks/TreeCycle/Rotation.lean), [Attachment](checks/TreeCycle/Attachment.lean) |
| §4. Common red neighbors | [Pairs](checks/TreeCycle/Pairs.lean), [Common](checks/TreeCycle/Common.lean) |
| §5. Embedding the tree | [Outside](checks/TreeCycle/Outside.lean), [Hall](checks/TreeCycle/Hall.lean), [Upper](checks/TreeCycle/Upper.lean) |
| §6. Shorter cycles | [Packing](checks/TreeCycle/Packing.lean), [Bondy](checks/TreeCycle/Bondy.lean) |

Two density bounds are proved in [External](checks/TreeCycle/External/).

- Erdős–Sós, adapted from [Tom Adamczewski / Epoch AI, GPT-6 Astra](https://github.com/tadamcz/erdos548/blob/4d1fc53e731c1bf68538543c47634ee761459ee9/Erdos548/Resolutions/Erdos548_192usd_21h.lean) · [Apache 2.0](checks/TreeCycle/External/ErdosSos.LICENSE) · [Notice](checks/TreeCycle/External/ErdosSos.NOTICE)
- Erdős–Gallai, adapted from [Dun Li Chan](https://github.com/Ehdunhackme/unsolvedmath/blob/409480d7c8fe4b6649087628a3ac6936578e46f3/proofs/opg-forcing-a-2-regular-minor.R1.H1.lean) · [MIT](checks/TreeCycle/External/ErdosGallai.LICENSE)

## Optional checks

With [lean4export](https://github.com/leanprover/lean4export/tree/d065b0009aed0520e9e99752847a33b337661690)
and [nanoda_bin](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25)
on `PATH`, run `python3 checks/verify.py --nanoda`. The Rust kernel checked
13,481 declarations. The export's SHA-256 was
`a80bc3d01f6cd9f2c69e508352dbbe23d742b01e817471dc3dcce1dd6b0b5bae`.

With NetworkX 3.7, these tests cover graphs through seven vertices and four
larger examples. The proof is independent of them.

~~~sh
python3 checks/check_atlas.py
python3 checks/check_families.py
~~~
