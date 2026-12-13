import TreeCycle.Graphs

/-!
# Ramsey numbers of trees and odd cycles

* TreeCycle.huang_zhang_chen resolves Conjecture 1 (arXiv 2607.17831).
* TreeCycle.sharp_threshold characterizes the all-tree threshold.
* TreeCycle.odd_formula gives the exact answer for each tree.
* TreeCycle.upper and TreeCycle.long_formula apply to both parities.
* TreeCycle.conjecture_graph and TreeCycle.odd_graph use graph copies.
* TreeCycle.long_graph gives the joint path and cycle result for trees.

TreeCycle.IsRamseyNumber is a least-order assertion, using simple graphs on
Fin k, Mathlib's ordinary copies in the complement, and simple closed walks
of the specified length in the given graph. See FORMAL.md for the proof map.
-/
