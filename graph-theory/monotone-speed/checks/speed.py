"""Exact leading coefficients for small lists of forbidden ordinary subgraphs.

A rooted tree is the sorted tuple of its rooted child trees. A message is
a bit set on the proper child subtrees of the trees under test. Z3 works
over exact rationals. Resource guards fail explicitly without a verdict.
"""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import inf, prod

import networkx as nx
import z3


def shape(tree, root, parent=None):
    return tuple(sorted(shape(tree, v, root) for v in tree[root] if v != parent))


def fragments(roots):
    pieces = set()
    todo = [child for root in roots for child in root]
    while todo:
        child = todo.pop()
        if child not in pieces:
            pieces.add(child)
            todo.extend(child)
    return tuple(sorted(pieces))


def choose_root(tree):
    """A central root often reduces the state space."""
    return min(
        (shape(tree, r) for r in nx.center(tree)),
        key=lambda w: (len(fragments([w])), -len(w), w),
    )


def choices(family, limit):
    forests = set()
    for graph in family:
        if graph.is_multigraph() or graph.is_directed() or nx.number_of_selfloops(graph):
            raise ValueError("expected finite simple undirected graphs")
        if not graph.number_of_edges():
            raise ValueError("forbidding an edgeless graph makes both counts eventually zero")
        if not nx.is_forest(graph):
            continue
        roots = {
            choose_root(graph.subgraph(part))
            for part in nx.connected_components(graph)
            if len(part) >= 2
        }
        forests.add(tuple(sorted(roots)))
    if not forests:
        return
    if prod(map(len, forests)) > limit:
        raise OverflowError("too many component choices")
    yield from sorted({tuple(sorted(set(c))) for c in product(*sorted(forests))})


def matching_test(bits):
    @lru_cache(maxsize=100000)
    def matches(rooted, incoming):
        if len(rooted) > len(incoming):
            return False
        if not rooted:
            return True
        child = bits[rooted[-1]]
        for i, mask in enumerate(incoming):
            if mask & child and (not i or mask != incoming[i - 1]):
                if matches(rooted[:-1], incoming[:i] + incoming[i + 1 :]):
                    return True
        return False

    return matches


@lru_cache(maxsize=50000)
def rooted_subset(small, large):
    if not small:
        return True
    return any(
        rooted_subset(small[0], branch) and rooted_subset(small[1:], large[:i] + large[i + 1 :])
        for i, branch in enumerate(large)
    )


def vertex_states(roots, limit=50000):
    """Return per-vertex incidence counts and which pairs can grow."""
    tests = fragments(roots)
    # Clipping must allow both full root tests and removing one incidence.
    cap = max(max(map(len, roots)), 1 + max(map(len, tests)))
    # Messages contain the leaf () and are closed under rooted subtrees.
    if 1 << (len(tests) - 1) > limit:
        raise OverflowError("too many message masks")
    bits = {test: 1 << i for i, test in enumerate(tests)}
    requirements = {bits[t]: sum(bits[r] for r in tests if rooted_subset(r, t)) for t in tests}
    masks = [
        m
        for m in range(1, 1 << len(tests), 2)
        if all(
            not (m & bit) or (m & required) == required for bit, required in requirements.items()
        )
    ]
    if len(masks) >= limit.bit_length() or (cap + 1) ** len(masks) > limit:
        raise OverflowError("too many vertex states")
    matches = matching_test(bits)
    states = []
    for frequencies in product(range(cap + 1), repeat=len(masks)):
        incoming = tuple(
            mask
            for mask, multiplicity in zip(masks, frequencies, strict=True)
            for _ in range(multiplicity)
        )
        if any(matches(r, incoming) for r in roots):
            continue
        counts = Counter()
        for i, a in enumerate(incoming):
            if i and a == incoming[i - 1]:
                continue
            other = incoming[:i] + incoming[i + 1 :]
            b = sum(bit for tree, bit in bits.items() if matches(tree, other))
            counts[a, b] = frequencies[masks.index(a)]
        states.append((dict(counts), {pair for pair, m in counts.items() if m == cap}))
    return states


def feasible(solver, condition):
    solver.push()
    solver.add(condition)
    answer = solver.check()
    if answer == z3.unknown:
        raise ArithmeticError(solver.reason_unknown())
    solver.pop()
    return answer == z3.sat


@dataclass(frozen=True)
class Solution:
    value: Fraction | float
    attained: bool
    states: int
    productive: int
    corrections: tuple[Fraction, ...] | None = None


def as_fraction(value):
    return Fraction(value.as_long()) if z3.is_int_value(value) else value.as_fraction()


def secondary_costs(solver, objective, density, live, states, x, extra):
    """Successive faces for the locally injective class, retaining zero penalties."""
    solver.push()
    solver.add(objective == density)
    remaining = sorted(live)
    costs = []
    while True:
        lost = [i for i in remaining if not feasible(solver, x[i] > 0)]
        if not lost:
            break
        remaining = [i for i in remaining if i not in lost]
        terms = [sum(states[i][0].values()) * x[i] + z3.Sum(extra[i]) for i in lost]
        cost = z3.Sum(terms)
        opt = z3.Optimize()
        opt.set(timeout=5000)
        opt.add(*solver.assertions())
        best = opt.minimize(cost)
        if opt.check() != z3.sat:
            raise ArithmeticError("secondary optimization failed")
        value = best.lower()
        if not best.upper().eq(value) or not (
            z3.is_int_value(value) or z3.is_rational_value(value)
        ):
            raise ArithmeticError("secondary objective has no finite optimum")
        if feasible(solver, cost < value) or not feasible(solver, cost == value):
            raise ArithmeticError("secondary optimum check failed")
        solver.add(cost == value)
        costs.append(as_fraction(value))
    solver.pop()
    return tuple(costs)


def solve_trees(roots, limit=50000, *, secondary=False):
    states = vertex_states(roots, limit)
    x = [z3.Real(f"x_{i}") for i in range(len(states))]
    extra = defaultdict(list)
    totals = defaultdict(list)
    solver = z3.Solver()
    solver.set(timeout=5000)
    solver.add(z3.Sum(x) == 1)
    zero = z3.RealVal(0)
    for i, (counts, saturated) in enumerate(states):
        solver.add(x[i] >= 0)
        for (a, b), count in sorted(counts.items()):
            incidences = x[i] * count
            if (a, b) in saturated:
                z = z3.Real(f"excess_{i}_{a}")
                solver.add(z >= 0)
                extra[i].append(z)
                incidences += z
            totals[a, b].append(incidences)
    for a, b in list(totals):
        if a != b:
            solver.add(z3.Sum(totals[a, b]) == z3.Sum(totals[b, a]))

    # The union of strictly feasible supports is feasible by averaging.
    # Recheck after each removal, since a zero-frequency state may still
    # carry excess in the closed relaxation.
    live = set(range(len(states)))
    while True:
        gone = [i for i in sorted(live) if not feasible(solver, x[i] > 0)]
        if not gone:
            break
        for i in gone:
            solver.add(x[i] == 0, z3.Sum(extra[i]) == 0)
            live.remove(i)
    if not live or not feasible(solver, z3.And([x[i] > 0 for i in sorted(live)])):
        raise ArithmeticError("no simultaneous positive witness")
    objective = sum((z3.Sum(values) for values in totals.values()), zero) / 2
    opt = z3.Optimize()
    opt.set(timeout=5000)
    opt.add(*solver.assertions())
    best = opt.maximize(objective)
    if opt.check() != z3.sat:
        raise ArithmeticError("optimizer failed")
    density = best.upper()
    if not (z3.is_int_value(density) or z3.is_rational_value(density)) or not density.eq(
        best.lower()
    ):
        raise ArithmeticError("no finite exact optimum")
    if feasible(solver, objective > density) or not feasible(solver, objective == density):
        raise ArithmeticError("failed to verify the closed optimum")
    actual = z3.And(
        objective == density, *[z3.Or(x[i] > 0, z3.Sum(extra[i]) == 0) for i in sorted(live)]
    )
    costs = None
    attained = feasible(solver, actual)
    if secondary:
        costs = secondary_costs(solver, objective, density, live, states, x, extra)
        if (not any(costs)) != attained:
            raise ArithmeticError("secondary objectives disagree with finite attainment")
    return Solution(as_fraction(density), attained, len(states), len(live), costs)


def local_expansion(trees, limit=50000):
    """Iterated costs for forbidden locally injective maps from a list of trees."""
    if not trees or any(not nx.is_tree(g) or len(g) < 2 for g in trees):
        raise ValueError("expected a nonempty list of nontrivial trees")
    return solve_trees(tuple(choose_root(g) for g in trees), limit, secondary=True)


def coefficient(family, limit=50000):
    """Leading labelled coefficient and whether a finite graph attains (1)."""
    if not isinstance(limit, int) or limit <= 0:
        raise ValueError("positive integer state bound required")
    results = [solve_trees(c, limit) for c in choices(family, limit)]
    return max(
        results,
        key=lambda s: (s.value, s.attained),
        default=Solution(inf, False, 0, 0),
    )
