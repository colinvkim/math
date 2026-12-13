"""Small deterministic tests of the three-path cover in §§3–5.

A vertex is an integer spine position or a private negative ear midpoint.
Test the combinatorial construction directly. The proof for all orders
and the unbounded label schedule remain in the paper.
"""

from fractions import Fraction
from itertools import chain, combinations, pairwise


def require(condition, failure):
    if not condition:
        raise ArithmeticError(failure)


def families(m, r):
    """Minimal r-covers, allowing at most one start and end internally.

    Choose the r initial ears by the subset ending before m. Add the
    other ears in increasing order of start, discarding a partial family
    as soon as its coverage of a processed position is inadequate.
    """
    def extend(x, ears, used):
        if sum(t > x for _, t in ears) < r:
            return
        if x == m - 1:
            tight = [
                z for z in range(1, m)
                if sum(s < z < t for s, t in ears) == r
            ]
            if all(any(s < z < t for z in tight) for s, t in ears):
                yield ears
            return
        yield from extend(x + 1, ears, used)
        for y in range(x + 2, m + 1):
            if y == m or y not in used:
                yield from extend(x + 1, ears + ((x, y),), used | {y})

    for count in range(min(r, m - 2) + 1):
        for ends in combinations(range(2, m), count):
            initial = tuple((0, y) for y in ends) + ((0, m),) * (r - count)
            yield from extend(1, initial, set(ends))


def reference(m, r):
    """Independent edge-subset test with explicit single-ear removals."""
    def covers(ears):
        return all(
            sum(a < x < b for a, b in ears) >= r
            for x in range(1, m)
        )

    pool = tuple(
        (x, y) for x in range(m) for y in range(x + 2, m + 1)
        if (x, y) != (0, m)
    )
    for k in range(len(pool) + 1):
        for edges in combinations(pool, k):
            if any(
                sum(e[side] == x for e in edges) > 1
                for x in range(1, m) for side in (0, 1)
            ):
                continue
            for p in range(r + 1):
                ears = tuple(sorted(edges + ((0, m),) * p))
                if covers(ears) and not any(
                    covers(ears[:i] + ears[i + 1:]) for i in range(len(ears))
                ):
                    yield ears


def pieces(m, r, ears):
    """Group all arches by the maximal one containing them."""
    live = {i + 1: i for i in range(r)}
    spare = set(range(r, len(ears)))
    arches = []
    for y in range(1, m):
        for label in live:
            if ears[live[label]][1] != y:
                continue
            available = [i for i in spare if ears[i][0] < y < ears[i][1]]
            require(available, (m, r, ears, y))
            i = max(available, key=lambda index: ears[index][0])
            spare.remove(i)
            arches.append((ears[i][0], y, label, i))
            live[label] = i
    require(not spare and all(ears[i][1] == m for i in live.values()), ears)

    arches.sort(reverse=True)
    while arches:
        left, right, label, i = arches.pop()
        box = {label: (left, right, i)}
        while arches and arches[-1][0] < right:
            x, y, label, i = arches.pop()
            require(left < x < y < right and label not in box, (ears, box))
            box[label] = (x, y, i)
        yield left, right, box


def append_interval(path, end):
    start = path[-1]
    step = 1 if start < end else -1
    return path + tuple(range(start + step, end + step, step))


def use_ear(path, i, ears):
    x, y = ears[i]
    require(path[-1] == x, (ears, i, path))
    return path + (-1 - i, y)


def initial(pair, ears):
    return {0: (0,), **{label: use_ear((0,), label - 1, ears) for label in pair}}


def transition(arms, target, piece, ears):
    """Naively assemble vertex sequences using the local sorted matching."""
    left, right, box = piece
    inputs = dict(arms)
    inputs[0] = append_interval(inputs[0], left)
    carried = {label: path for label, path in arms.items() if label and label not in box}
    present = {label: path for label, path in inputs.items() if label not in carried}
    for label, path in present.items():
        if label:
            require(path[-1] == box[label][1], (label, path, piece))
    starts = {label: box[label][0] for label in target if label not in carried}
    starts[0] = right
    a = sorted(present.values(), key=lambda path: path[-1])
    b = sorted(starts.items(), key=lambda row: row[1])
    for path, (label, end) in zip(a, b, strict=True):
        extended = append_interval(path, end)
        carried[label] = use_ear(extended, box[label][2], ears) if label else extended
    return carried


def inspect_paths(m, arms, ears):
    """Validate three independent actual paths, then read retained spine edges."""
    paths = [append_interval(arms[0], m)] + [p for label, p in arms.items() if label]
    require(len(paths) == 3 and all(p[0] == 0 and p[-1] == m for p in paths), paths)
    internal = list(chain.from_iterable(path[1:-1] for path in paths))
    require(len(set(internal + [0, m])) == len(internal) + 2, ("collision", paths))
    retained = set()
    for path in paths:
        for u, v in pairwise(path):
            if min(u, v) >= 0:
                require(abs(u - v) == 1, (u, v, paths))
                retained.add(min(u, v))
            elif u < 0:
                require(ears[-1 - u][1] == v, (u, v, paths))
            else:
                require(ears[-1 - v][0] == u, (u, v, paths))
    return set(range(m)) - retained


def schedules(m, r, ears):
    """All unchanged pairs, plus every change with the common-edge rule."""
    layers = list(pieces(m, r, ears))
    choices = list(combinations(range(1, r + 1), 2))

    def extend(i, pair, arms, expected):
        if i == len(layers):
            missing = inspect_paths(m, arms, ears)
            require(missing == expected, (ears, arms, expected, missing))
            return 1
        count = 0
        _, _, box = layers[i]
        for target in choices:
            if target == pair:
                loss = set()
                for label in target:
                    if label in box:
                        x, y, _ = box[label]
                        loss.symmetric_difference_update(range(x, y))
            else:
                group = set(pair + target)
                if not group <= box.keys():
                    continue
                if max(box[k][0] for k in group) >= min(box[k][1] for k in group):
                    continue
                a, b = sorted(box[k][0] for k in target)
                c, d = sorted(box[k][1] for k in pair)
                loss = set(range(a, b)) | set(range(c, d))
            next_arms = transition(arms, target, layers[i], ears)
            count += extend(i + 1, target, next_arms, expected | loss)
        return count

    return sum(extend(0, pair, initial(pair, ears), set()) for pair in choices)


def control():
    """A change among merely touching inner arches creates a collision."""
    ears = ((0, 3), (0, 4), (0, 5), (0, 6), (1, 7), (2, 7), (3, 7), (4, 7))
    block, = pieces(7, 4, ears)
    bad = transition(initial((1, 2), ears), (2, 3), block, ears)
    try:
        inspect_paths(7, bad, ears)
    except ArithmeticError as exc:
        if exc.args[0][0] == "collision":
            print("Negative control detected the illegal change among touching arches.")
            return
        raise
    raise ArithmeticError(("negative control passed incorrectly", bad))


def constants():
    eps = Fraction(1, 10**30)
    eta = Fraction(1, 10**20)
    reduced = 10**4 * eta
    require(2 * 10**8 < eps * 10**50, "arm truncation")
    require((2 + eta) * (Fraction(1, 3) - 3 * eps) > Fraction(2, 3) + eps, "final gain")
    chain_cost = 5 + 3 * 4 * (1 + 10)
    total_cost = 300 + 3 * 2 * 2 * (300 + 1)
    require(chain_cost * 2 < 300 and total_cost == 3912 < 10**4, "contractions")
    width = 4096
    require(width + 2 * 64 < 5000 and 10**7 - 63 * (width - 1) >= 1000, "bands")
    require(3 + 2 * 5000 * 2 * 3 < 10**5, "grouping")
    busy = 4 * (64 + width * 10**5 * reduced) / (width - 64)
    test_cost = reduced + 2 * busy
    remaining = 1 - 44 * reduced - 5 * test_cost
    require(test_cost < Fraction(13, 100) and 6 * 10**7 < 10**8, "cuts")
    require(remaining > Fraction(1, 4) > 3 * (2 * 30 + 6) * reduced, "contradiction")
    print("Exact inequalities passed, with surviving normalized length at least", remaining)


def main():
    count = total = 0
    for r in range(2, 5):
        rows = []
        for m in range(2, 10):
            models = list(families(m, r))
            if m <= 6:
                require(sorted(models) == sorted(reference(m, r)), ("enumerator", m, r))
            volume = sum(schedules(m, r, ears) for ears in models)
            count += len(models)
            total += volume
            rows.append((len(models), volume))
        print(f"r={r} and m=2…9, (families, schedules) {rows}")
    print(f"{count} abstract minimal ear families and {total} schedules")
    require((count, total) == (42701, 175120), (count, total))
    control()
    constants()


if __name__ == "__main__":
    main()
