"""Test reversal ambiguity, the gap budget and recovery of two variable tails."""

from itertools import combinations, combinations_with_replacement, product


def tree_code(n, edges):
    graph = [[] for _ in range(n)]
    for a, b in edges:
        graph[a].append(b)
        graph[b].append(a)

    def code(x, parent):
        return "(" + "".join(sorted(code(y, x) for y in graph[x] if y != parent)) + ")"

    return min(code(x, -1) for x in range(n))


def spines():
    compared = unique = 0
    for gaps in combinations_with_replacement(range(1, 5), 6):
        n = sum(gaps) + len(gaps) + 5
        sites = [2 + sum(gaps[:i]) for i in range(1, len(gaps) + 1)]
        catalog = {}
        for choices in product((False, True), repeat=len(gaps)):
            selected = tuple(x for x, use in zip(sites, choices, strict=True) if use)
            m = n - len(selected)
            edges = [(i - 1, i) for i in range(1, m)] + [(x, m + i) for i, x in enumerate(selected)]
            code = tree_code(n, edges)
            backward = tuple(m - 1 - x for x in reversed(selected))
            if code in catalog and catalog[code] not in (selected, backward):
                raise ValueError(("extra ambiguity", selected, catalog[code]))
            catalog[code] = selected
            compared += 1
        if len(catalog) < 2 ** (len(gaps) - 1):
            raise ValueError("Too few tree types")
        unique += len(catalog)
    print("spine choices and sum of type counts", compared, unique)


def budget():
    tested = 0
    for gaps in combinations_with_replacement(range(1, 7), 8):
        for mask in range(256):
            spent = sum(g for i, g in enumerate(gaps) if mask >> i & 1)
            # Choose arbitrary disjoint intervals of spent gaps. Consecutive
            # spent gaps give the largest possible count of internal changes.
            changes = sum(
                x != y and (mask >> i) & 3 == 3
                for i, (x, y) in enumerate(zip(gaps[:-1], gaps[1:], strict=True))
            )
            if spent < sum(gaps[: mask.bit_count()]) or changes * (changes + 1) > 2 * spent:
                raise ValueError(("disjoint gaps", gaps, mask))
            tested += 1
    print("gap budgets", tested)


def recover_tails():
    shapes = {}
    total = 0
    for count in range(1, 5):
        for contacts in combinations(range(7), count):
            if contacts[0] != 0:
                continue
            for left, right in product(range(2, 6), repeat=2):
                n = left + right + contacts[-1] + 2
                edges = [(x - 1, x) for x in range(1, n - 1)] + [
                    (left + x, n - 1) for x in contacts
                ]
                # Rooted distance computation on the entire graph, cycles allowed.
                adj = [set() for _ in range(n)]
                for x, y in edges:
                    adj[x].add(y)
                    adj[y].add(x)
                near = {}
                frontier = {x for x in range(n) if len(adj[x]) >= 3}
                depth = 0
                while frontier:
                    near.update(dict.fromkeys(frontier, depth))
                    frontier = set().union(*(adj[x] for x in frontier)) - near.keys()
                    depth += 1
                observed = sorted(near[x] for x in range(n) if len(adj[x]) == 1 and near[x] > 1)
                if observed != sorted((left, right)):
                    raise ValueError(("lost tails", contacts, left, right, observed))
                shapes[contacts] = True
                total += 1
    print("contact patterns and tail tests", len(shapes), total)


if __name__ == "__main__":
    spines()
    budget()
    recover_tails()
