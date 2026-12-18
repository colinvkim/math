# Lean verification

[Paper](paper.pdf) · [Checked statements](checks/formal.toml) · [Instructions](../../checks/)

[Boundary.question51](checks/Boundary/Ramsey.lean) proves that the
least forcing order $R$ of the double star with $2m,m$ private
leaves satisfies
$$
       21\lfloor m/5\rfloor+1\le R\le\lfloor(21m+11)/5\rfloor
$$
for every natural $m$, subject only to [EightTest](checks/Boundary/Certificate.lean).
The upper endpoint equals $\lceil(21m+7)/5\rceil$. The external
calculation verifying EightTest is described below. No external
calculation enters [the lower bound](checks/Boundary/Kneser.lean).

The Lean graph is an ordinary simple graph on the disjoint sum
of the two stars, with an edge between their centers. Containment
is Mathlib's `⊑`, an injective edge-preserving map. The definition
`Forces p n m` quantifies over every finite vertex type of
cardinality $p$ and every simple graph on it, using the complement
for the second color. [Copies](checks/Boundary/Copies.lean) proves
the two-leaf-set criterion. [Symmetry](checks/Boundary/Symmetry.lean)
proves the full color reduction of Norin, Sun and Zhao in its order
range. Also `exact_ray` gives $R(S(10q,5q-1))=21q+1$ for
every positive $q$, under the same EightTest.

## The interface with integer computation

The formal premise is an existential assertion about an
integer-valued function $f$ on simple graphs on `Fin 8`.
There are two requirements.

1. The inductive predicate `Positive f` builds $f$ from zero,
   sums, scaling by natural numbers, products of an integer flag
   function on two samples, marked products and scalar marks.
   The matching choices of root and list positions are specified
   by [Sampling](checks/Boundary/Sampling.lean).
2. After adding back one unit on each of two particular scalar
   rows, the sum over all $8!$ orders is nonpositive on every graph.

Here is the witness supplied by [the file](checks/boundary.json.gz),
using the bit convention and flag numbers of
[the finite lemma in §2](paper.pdf#page=6).

* For each matrix row $v$ take the function on six-position graphs
  that is zero for the wrong root mask, and otherwise is the
  entry of $v$ at the flag number. Use `Positive.plain` with
  $t=4,u=2$ or `Positive.marked` with $t=5,u=1$.
  Scale each by 20160 and sum. The two masks agree because the
  samples share their roots. Expanding the Gram entry gives
  exactly this sum of products.
* For a scalar take the function on seven-position graphs equal
  to the stored scalar for the given mask and zero elsewhere.
  Subtract one unit at mask 0 marking vertex 0 and one at mask 1
  marking the pair 0,2. Both checkers require these entries to be
  positive. Their original values are 4060163520 and 7452388800.
  All coefficients remain natural. Use `Positive.scalar` and add.
* This gives $f$. The formal `score f` adds exactly those two
  units back. Its `orbitSum` is the integer $T$ checked independently
  in [Python](checks/check_boundary.py) and [C++](checks/census.cpp)
  with [a separate parser](checks/census.py).

The checkers and the translation from JSON to this witness are
outside the Lean kernel. The axiom audit reports assumptions on
constants. It does not discharge a premise in a theorem statement.

## From the premise to the bound

[Marks](checks/Boundary/Marks.lean) derives the weaker common
neighbor bound for adjacent vertices. All sums have integer
coefficients. Sampling uses every function into the vertex
set, including functions taking equal values at several positions.
The two lists give a square after summation. A marked row has
a further independent last position, giving a nonnegative
factor for each root choice. Averaging over orders and applying
the sign test forces both distinguished scalars to have total zero.
The first implies degree $10|V|/21$ at every vertex. The second
implies common count $6|V|/21$ on nonedges between vertices
with different open neighborhoods. The Ramsey upper bound then
follows from the color reduction.

## Classification at equality

[SharpTest](checks/Boundary/Equality.lean) uses the same
witness, with one extra requirement. Every graph of permutation
sum zero has two-subset labels giving adjacency by disjointness.
Both integer checkers test this. The label function can take
the same value on different positions.

Under SharpTest the result
[weighted_classification](checks/Boundary/Weights.lean)
is an equivalence on any nonempty finite graph with positive
weights in a linearly ordered commutative ring. The conditions
are $21d_x\le10W$ and $21c_{xy}\ge6W$ at nonedges, where
$W$ is total weight and repeats count. For two or more vertices
`WeightedBounds.from_distinct` supplies repeats automatically.
The conclusion is a labeling by pairs in $[7]$, of total weight
$W/21$ per label, with adjacency exactly disjointness. The
formal statement multiplies through by 21.

* [Elimination](checks/Boundary/Elimination.lean) proves
  `Signs.same_signs`, an integral model for finitely many
  homogeneous linear signs with integral coefficients. Eliminate
  one coordinate at a time by comparing all upper and lower
  thresholds. Clear denominators and double the resulting
  scale to allow strict comparisons at both ends.
  [Mass](checks/Boundary/Mass.lean) simultaneously preserves all
  subset-mass comparisons with coefficients bounded by 21.
  Integer weights can be implemented by vertex replication.
* The two distinguished marks give the exact degrees and common
  counts. SharpTest also forbids a closed walk of length five
  among the nonneighbors of any one vertex.
  [Shell](checks/Boundary/Shell.lean) obtains a bipartition of
  its nonneighbors outside its twin class.
  [Partners](checks/Boundary/Partners.lean) shows that each
  vertex misses precisely one whole twin class across that split
  and all twin classes have equal size.
* [Lines](checks/Boundary/Lines.lean) recovers seven maximum
  independent sets, with two through each vertex. These give
  the labels. [Classification](checks/Boundary/Classification.lean)
  obtains an isomorphism, and `critical_ray` proves that for
  $q\ge2$ all colorings of order $21q$ avoiding $S(10q,5q-1)$
  are this balanced construction, up to color and isomorphism.
  Returning to arbitrary weights, the integral labels are constant
  on the copies of each original vertex. The preserved comparisons
  give equal weight for each of the 21 classes.

## Replay

Keep the [bistar](../bistar-star/) and [tree–cycle](../tree-cycle-ramsey/)
directories alongside this one. From the directory containing this paper, run

~~~sh
python3 checks/check_boundary.py
python3 checks/census.py checks/boundary.json.gz
python3 ../../checks/verify.py
~~~

The first two commands independently enumerate 12,346 classes. Both
should find 612 zeros, no positive sums and the same SHA-256 digest
for the sorted permutation sums,
`199cdbe748f7f367362a86548974c053a2d146fdc8295171fd3b886116967ab9`.
The second command requires Clang or GCC with C++17 and 128-bit integers.

Add `--nanoda` to the last command for the [second kernel](../../checks/).
The [entry list](checks/formal.toml) selects the theorems for that check.
The Lean inventory also checks all declarations in the project and
their transitive axioms. The asymptotic stability
argument, the integer corrections away from the exact ray and
the transfer to other trees remain written proofs.
