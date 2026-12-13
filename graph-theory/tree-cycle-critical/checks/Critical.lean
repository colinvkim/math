import Critical.Balanced

/-!
# Tree–cycle critical colorings

* TreeCycle.critical_iff gives the exact coloring below the tie.
* TreeCycle.unique_critical classifies uniqueness at the preceding order.
* TreeCycle.even_boundary gives exact values for an even length.
* TreeCycle.balanced_critical classifies all long-cycle colorings for
  trees with equal sides, including both parities. The proof distinguishes
  whether the tree admits a perfect matching.
* TreeCycle.boundary_omitted is the stronger circumference bound.
* TreeCycle.Longest.spectrum gives the cycle lengths at quarter density.

See FORMAL.md for the statement map and the local dependency.
-/
