"""Independent deletions governing the labelled and unlabelled growth tests."""

from functools import lru_cache
from typing import NamedTuple

from deletion import encode, parts, states


def minimum(table, key, value):
    if key not in table or value < table[key]:
        table[key] = value


@lru_cache(maxsize=40000)
def costs(shape, mode):
    """Cut, kept alone from the parent, and options with the parent retained.

    For a retained child with its parent present, remember only whether the child
    is a leaf, the count of cubic vertices in this component and whether the
    parent must be a leaf to satisfy the nearest branch.
    """
    if mode not in ("linear", "fork", "tripod"):
        raise ValueError("Unknown shape requirement")
    cap = 2 if mode == "linear" else 3
    cut = 1
    # Count retained children, cubic vertices below, incident leaf, pending demand.
    options = {(0, 0, False, False): 0}
    for child in shape:
        removed, kept, attached = costs(child, mode)
        cut += kept
        updated = {}
        for key, cost in options.items():
            minimum(updated, key, cost + removed)
            count, hubs, leaf, demand = key
            if count == cap:
                continue
            for (is_leaf, extra, pending), child_cost in attached:
                if hubs + extra <= 1:
                    new = (count + 1, hubs + extra, leaf or is_leaf, demand or pending)
                    minimum(updated, new, cost + child_cost)
        options = updated
    detached, attached = [], {}
    for (count, hubs, leaf, demand), cost in options.items():
        for parent in (0, 1):
            d = count + parent
            total = hubs + int(d == 3)
            if d > cap or total > 1 or (demand and d != 1):
                continue
            pending = mode == "fork" and d == 3 and not leaf
            if parent:
                minimum(attached, (d == 1, total, pending), cost)
            elif not pending:
                detached.append(cost)
    return cut, min(detached), tuple(attached.items())


class Thresholds(NamedTuple):
    star: int
    linear: int
    fork: int
    tripod: int

    def regime(self, budget):
        if budget < 0:
            raise ValueError("Nonnegative deletion budget required")
        if budget >= max(self.star, self.linear):
            return "polynomial"
        if budget < self.tripod:
            return "factorial"
        if budget < self.fork or budget + 1 < self.linear:
            return "exponential"
        if budget >= self.star:
            return "partition"
        return "subexponential-unbounded"


def thresholds(tree):
    small, _ = parts(tree)
    shape = encode(tree, next(iter(small)))
    return Thresholds(
        min(states(shape, len(tree))[:2]),
        *(min(costs(shape, mode)[:2]) for mode in ("linear", "fork", "tripod")),
    )
