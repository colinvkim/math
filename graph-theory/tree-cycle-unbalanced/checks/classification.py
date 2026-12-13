"""Recognition at the critical order. Graphs are simple, undirected, with arbitrary node names.

Call classify(tree, blue, m). Finer entry points are templates(tree, exterior, contacts)
and allowed(tree, red_inside, exterior, contacts). The exterior graph is always blue.
A missing key in contacts means no blue cross edge at that exterior vertex.
"""

from collections import Counter
from collections.abc import Hashable
from dataclasses import dataclass
from itertools import combinations, islice, permutations

import networkx as nx


def _simple(graph):
    if graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph):
        raise ValueError("Expected a simple undirected graph")


def parts(tree):
    _simple(tree)
    if len(tree) < 3 or not nx.is_tree(tree):
        raise ValueError("Expected a tree on at least three vertices")
    small, large = sorted(nx.bipartite.sets(tree), key=len)
    if len(small) == len(large):
        raise ValueError("The two parts must have different sizes")
    return small, large


def _legal(exterior, contacts):
    if not contacts.keys() <= exterior.nodes or None in contacts.values():
        return False
    return all(
        len({contacts[u] for u in component if u in contacts}) <= 1
        for component in nx.connected_components(exterior)
    )


@dataclass(frozen=True)
class Pattern:
    """Vertices are numbered in traversal order. Parents precede children.

    A component is a tuple of (parent index, forbidden marks, must use a mark).
    The root has parent -1. Indices start again at zero in each component.
    """

    components: tuple[tuple[tuple[int, frozenset[Hashable], bool], ...], ...]


def _schemes(tree, deleted, small, marked):
    """Generate a traversal of the residual forest, or None if it can be skipped."""
    centers = small - deleted
    live = {y for x in centers for y in tree[x]}
    if not (deleted - small) <= live or not nx.is_connected(tree.subgraph(centers | live)):
        return None
    # Every deleted small-side vertex has at most one neighbor in this connected set.
    rest = tree.subgraph(tree.nodes - deleted)
    forks = [u for u in rest if u not in small and rest.degree[u] >= 2]
    if len(forks) > 1 or (forks and not marked):
        return None
    fork = forks[0] if forks else None
    components = []
    for group in nx.connected_components(rest):
        if len(group) == 1:
            continue
        root = fork if fork in group else max((u for u in rest if u in group), key=rest.degree)
        index = {root: 0}
        order = [(root, -1, root == fork)]
        for parent, child in nx.bfs_edges(rest, root):
            index[child] = len(index)
            order.append((child, index[parent], False))
        components.append(order)
    return components


def templates(tree, exterior, contacts):
    """Yield the focused list. It depends on the tree, blue exterior and marks alone."""
    small, _ = parts(tree)
    _simple(exterior)
    if len(exterior) != len(small) - 1 or not _legal(exterior, contacts):
        raise ValueError("Invalid exterior or contact map")
    seen = set()
    # Larger deletions often lead to smaller obstructions.
    for size in range(len(exterior), 0, -1):
        for vertices in combinations(tree, size):
            deleted = set(vertices)
            scheme = _schemes(tree, deleted, small, bool(contacts))
            if scheme is None:
                continue
            edges = list(tree.subgraph(vertices).edges)
            for positions in permutations(exterior, size):
                f = dict(zip(vertices, positions, strict=True))
                if any(exterior.has_edge(f[i], f[j]) for i, j in edges):
                    continue
                components = []
                for block in scheme:
                    rules = []
                    for i, parent, must_mark in block:
                        forbidden = frozenset(
                            contacts[f[j]] for j in tree[i] if j in deleted and f[j] in contacts
                        )
                        rules.append((parent, forbidden, must_mark))
                    components.append(tuple(rules))
                pattern = Pattern(tuple(components))
                if pattern not in seen:
                    seen.add(pattern)
                    yield pattern
                if not components:
                    return


def _images(block, red, marks):
    """Enumerate the image sets of one connected component."""
    placed = []

    def visit():
        if len(placed) == len(block):
            yield frozenset(placed)
            return
        parent, forbidden, marked = block[len(placed)]
        if parent == -1:
            pool = marks if marked else red
        else:
            pool = red[placed[parent]]
        for w in pool:
            if w not in forbidden and w not in placed:
                placed.append(w)
                yield from visit()
                placed.pop()

    yield from visit()


def occurs(pattern, red, marks):
    """Linear time for fixed tree and bounded degree, given sparse adjacency lists."""
    total = sum(map(len, pattern.components))
    lists = []
    for block in pattern.components:
        used = set()
        count = 0
        images = set()
        for image in _images(block, red, marks):
            if used.isdisjoint(image):
                count += 1
                used.update(image)
                if count == total:
                    # The other components together can hit at most total - 1 of these.
                    break
            images.add(image)
        else:
            if not images:
                return False
            # Every image meets 'used'. Bounded degree and connectivity bound this list.
            lists.append(images)
    lists.sort(key=len)

    def place(i, taken):
        if i == len(lists):
            return True
        return any(place(i + 1, taken | image) for image in lists[i] if taken.isdisjoint(image))

    return place(0, frozenset())


def allowed(tree, red, exterior, contacts):
    """Test a proposed large-block construction, including the empty exterior."""
    small, large = parts(tree)
    _simple(red)
    _simple(exterior)
    z = len(small) - 1
    if len(red) < 2 * len(large) + z or len(exterior) != z:
        raise ValueError("Wrong part sizes for the long-cycle range")
    if red.nodes & exterior.nodes:
        raise ValueError("Interior and exterior must use disjoint names")
    marks = set(contacts.values())
    if not marks <= red.nodes or not _legal(exterior, contacts):
        return False
    if any(degree >= len(large) for _, degree in red.degree):
        return False
    return not any(occurs(p, red, marks) for p in templates(tree, exterior, contacts))


def classify(tree, blue, m):
    """Return 'split', 'block', or None. No target search in the input coloring."""
    small, large = parts(tree)
    _simple(blue)
    a, b = len(small), len(large)
    if m < a + 2 * b or len(blue) != m + a - 2:
        raise ValueError("Expected m >= a + 2b and order m + a - 2")
    if a > 1 and m == a + 2 * b and m % 2:
        side = set(blue[next(iter(blue))])
        other = blue.nodes - side
        if len(side) == a + b - 1 and all(
            set(blue[u]) == (other if u in side else side) for u in blue
        ):
            return "split"
    inside = {v for v, degree in blue.degree if degree > a - 1}
    if len(inside) != m - 1:
        return None
    exterior = blue.subgraph(blue.nodes - inside)
    contacts = {}
    for z in exterior:
        neighbors = inside & blue[z].keys()
        if len(neighbors) > 1:
            return None
        if neighbors:
            contacts[z] = next(iter(neighbors))
    red = nx.complement(blue.subgraph(inside))
    return "block" if allowed(tree, red, exterior, contacts) else None


def independent_threshold(tree):
    """Minimum residual maximum degree after < a independent deletions."""
    small, _ = parts(tree)
    d = min(tree.degree[x] for x in small)
    if d == 1:
        return 1
    limit = d - 1
    root = next(iter(tree))
    children = dict(nx.bfs_successors(tree, root))
    order = list(nx.bfs_tree(tree, root))
    inf = len(tree) + 1
    costs = {}
    for u in reversed(order):
        # Costs for deleting u, keeping u with no retained parent,
        # and keeping u with a retained parent. Adjacent deletions are forbidden.
        sub = [costs[v] for v in children.get(u, ())]
        deleted = 1 + sum(t[1] for t in sub)
        base = sum(t[0] for t in sub)
        changes = sorted(min(0, t[2] - t[0]) for t in sub)
        no_parent = base + sum(changes[:limit])
        kept_parent = base + sum(changes[: limit - 1])
        costs[u] = tuple(min(c, inf) for c in (deleted, no_parent, kept_parent))
    return limit if min(costs[root][:2]) < len(small) else d


def exterior_threshold(tree, exterior):
    """The fixed-exterior parameter. Suitable for small exteriors."""
    small, _ = parts(tree)
    _simple(exterior)
    if len(exterior) != len(small) - 1:
        raise ValueError("Wrong exterior order")
    best = min(tree.degree[x] for x in small)
    target = nx.complement(exterior)
    for size in range(len(exterior), 0, -1):
        for vertices in combinations(tree, size):
            deleted = set(vertices)
            delta = max(sum(j not in deleted for j in tree[i]) for i in tree if i not in deleted)
            if (
                delta < best
                and nx.isomorphism.GraphMatcher(
                    target, tree.subgraph(vertices)
                ).subgraph_is_monomorphic()
            ):
                best = delta
                if best == 0:
                    return 0
    return best


def star_witness(tree, q):
    """Return contact counts on q star leaves, or None if degree q is impossible.

    Requires minimum degree at least two in the small part. Exterior components
    are singletons. Unused vertices inside are isolated and unmarked.
    """
    small, _ = parts(tree)
    z = len(small) - 1
    if min(tree.degree[x] for x in small) < 2 or q < 1:
        raise ValueError("Need minimum small-side degree at least two and q positive")
    demands = [[tree.degree[j] - 1 for j in tree[x]] for x in small if tree.degree[x] <= q]
    for low in range(z // q + 1):
        if all(
            max(row) > z - low or (len(row) == q and min(row) > (q - 1) * low) for row in demands
        ):
            return (z - (q - 1) * low,) + (low,) * (q - 1)
    return None


def max_internal_degree(tree):
    """Exact maximum red degree in the block family for any unbalanced tree."""
    small, _ = parts(tree)
    d = min(tree.degree[x] for x in small)
    if d == 1:
        for q in range(len(small) - 2, 0, -1):
            if leaf_witness(tree, q) is not None:
                return q
        return 0
    for q in range(max(d, len(small) - 1), d - 1, -1):
        if star_witness(tree, q) is not None:
            return q
    return d - 1


def exterior_obstructions(tree):
    """Return forbidden star forests for the exterior, given by sorted arm counts.

    Cut edges point towards the endpoint in the smaller tree part. Only positive
    weights and pairwise disjoint branches can contribute to a minimal obstruction.
    """
    small, large = parts(tree)
    target = len(large) - len(small) + 1
    edges = []
    for x in small:
        for y in tree[x]:
            branch = nx.node_connected_component(nx.restricted_view(tree, [y], []), x)
            weight = len(branch & large) - len(branch & small)
            if weight > 0:
                edges.append((y, branch, weight))
    found = set()

    def select(start, remaining, used, tips):
        if remaining <= 0:
            found.add(tuple(sorted((tips.count(y) for y in set(tips)), reverse=True)))
            return
        for i in range(start, len(edges)):
            y, branch, weight = edges[i]
            if not (used & branch):
                select(i + 1, remaining - weight, used | branch, [*tips, y])

    select(0, target, set(), [])
    return found


def exterior_allows(tree, exterior):
    """Does this exterior admit any completion?"""
    if len(exterior) != len(parts(tree)[0]) - 1:
        raise ValueError("Wrong exterior order")
    red_out = nx.complement(exterior)
    for signature in exterior_obstructions(tree):
        pattern = nx.disjoint_union_all([nx.star_graph(arms) for arms in signature])
        if nx.isomorphism.GraphMatcher(red_out, pattern).subgraph_is_monomorphic():
            return False
    return True


def near_allowed(tree, red, exterior, contacts):
    """Closed rule for imbalance one, independent of the focused pattern generator."""
    small, large = parts(tree)
    if len(large) != len(small) + 1:
        raise ValueError("This test requires b = a + 1")
    if len(red) < 2 * len(large) + len(small) - 1 or len(exterior) != len(small) - 1:
        raise ValueError("Wrong part sizes")
    marks = set(contacts.values())
    if not marks <= red.nodes or not _legal(exterior, contacts):
        return False
    if min(tree.degree[x] for x in small) == 1:
        return red.number_of_edges() == 0 and exterior_allows(tree, exterior)
    if len(small) == 1:
        return all(degree <= 1 for _, degree in red.degree)
    if red.number_of_edges() <= 1:
        return True
    if not any(tree.degree[y] == len(small) for y in large):
        return False
    return all(
        len(set(e) & set(f)) == 1 and set(e) ^ set(f) <= marks
        for e, f in combinations(red.edges, 2)
    )


def bounded_part(red, marks, r):
    """Return J_r and its distance-two vertices, in the original node names."""
    near = set(marks) | {u for u, d in red.degree if d > r}
    boundary = near
    for _ in range(2):
        boundary = {v for u in boundary for v in red[u]} - near
        near.update(boundary)
    return red.subgraph(near).copy(), boundary


def free_degree(tree, red, exterior, contacts):
    """Return (largest safe r, J_r, boundary). None means a forbidden interior.

    This entry point accepts even unpadded small graphs. The required number of
    extra isolated vertices for the long-cycle range is understood.
    """
    _, large = parts(tree)
    marks = set(contacts.values())
    if not marks <= red.nodes or not _legal(exterior, contacts):
        return None
    if any(d >= len(large) for _, d in red.degree):
        return None
    threshold = exterior_threshold(tree, exterior)
    if not threshold:
        return None
    patterns = tuple(templates(tree, exterior, contacts))
    for r in reversed(range(threshold)):
        core, boundary = bounded_part(red, marks, r)
        test = core.copy()
        if r > 0:
            for _ in tree:
                root = object()
                test.add_edges_from((root, object()) for _ in range(r))
        if not any(occurs(pattern, test, marks) for pattern in patterns):
            return r, core, boundary
    return None


def leaf_witness(tree, q):
    """Sizes of saturated exterior cliques at the center, then the q leaves.

    Return None when no such degree occurs in the block family. This case
    requires a leaf on the small side. See DEGREES.md for the derivation.
    """
    small, _ = parts(tree)
    z = len(small) - 1
    leaves = [x for x in small if tree.degree[x] == 1]
    if not leaves or q < 1:
        raise ValueError("Need a small-side leaf and a positive degree")
    ell = len(leaves)
    parents = {y for x in leaves for y in tree[x]}
    if len(parents) != 1 or q + 1 > z:
        return None
    y = parents.pop()
    other = small - set(tree[y])
    if any(q >= tree.degree[x] for x in other):
        return None
    children = dict(nx.bfs_successors(tree, y))
    weights = {}
    for u in reversed(list(nx.bfs_tree(tree, y))):
        # Each arm is measured by its excess over degree two on the small side.
        weights[u] = max(0, tree.degree[u] - 2) if u in small else 0
        weights[u] += sum(weights[v] for v in children.get(u, ()))
    roots = sorted((x for x in tree[y] if x not in leaves), key=weights.get)
    excesses = [weights[x] for x in roots]
    total = 0
    theta = 0
    while total < ell:
        total += excesses[theta]
        theta += 1
    base = ell + len(other) - 1 + theta
    if (q + 1) * base > z:
        return None
    extra = 0
    for i, x in enumerate(roots):
        if q == 1:
            saving = 1
        else:
            choices = sorted((weights[u] + 1 for u in children[x]), reverse=True)
            saving = sum(choices[: q - 1])
            if len(choices) >= q and any(tree.degree[u] == 1 for u in children[x]):
                saving += 1
        rest = total - (excesses[i] if i < theta else excesses[theta - 1])
        if excesses[i] - saving + rest <= ell - 2:
            extra = 1
            break
    load = base + extra
    if base + q * load > z:
        return None
    return (z - q * load,) + (load,) * q


def packing_witness(tree, q=None):
    """An independent deletion leaving only stars of at most q edges.

    Requires q*a > b-a. The default q is best possible over all trees
    with these part sizes. The returned set is a tree-side certificate,
    independent of m, the coloring and its contacts.
    """
    small, large = parts(tree)
    a, b = len(small), len(large)
    if q is None:
        q = (b - a) // a + 1
    if type(q) is not int or q * a <= b - a:
        raise ValueError("The pruning guarantee requires q*a > b-a")
    for x in small:
        if tree.degree[x] <= q:
            return small - {x}
    start = next(iter(large))
    children = dict(nx.bfs_successors(tree, start))
    score = {}
    retained = {}
    for u in reversed(list(nx.bfs_tree(tree, start))):
        keep = list(children.get(u, ()))
        if u in small:
            removed = {v for v in keep if score[v] <= 0}
            if len(removed) < q:
                retained[u] = [v for v in keep if v not in removed]
                start = u
                break
            # Take exactly q, keeping any additional nonpositive children.
            cut = set(islice((v for v in keep if v in removed), q))
            keep = [v for v in keep if v not in cut]
        score[u] = sum(score[v] for v in keep) + (2 + q - tree.degree[u] if u in small else 0)
        retained[u] = keep
    region = set()
    stack = [start]
    while stack:
        u = stack.pop()
        region.add(u)
        stack.extend(retained[u])
    return small ^ region


def two_allowed(tree, red, exterior, contacts):
    """Exact case b=a+2. No search over interior patterns."""
    small, large = parts(tree)
    _simple(red)
    _simple(exterior)
    a = len(small)
    if len(large) != a + 2:
        raise ValueError("This test requires b = a + 2")
    if len(red) < 3 * a + 3 or len(exterior) != a - 1 or red.nodes & exterior.nodes:
        raise ValueError("Wrong block or exterior")
    counts = Counter(contacts.values())
    if not counts.keys() <= red.nodes or not _legal(exterior, contacts):
        return False
    h = red.number_of_edges()
    if any(tree.degree[x] == 1 for x in small):
        if h == 0:
            return exterior_allows(tree, exterior)
        return (
            h == 1
            and a == 3
            and leaf_witness(tree, 1) is not None
            and all(counts[v] == 1 for v in next(iter(red.edges)))
        )
    delta = max(d for _, d in red.degree)
    if a <= 2:
        return delta <= 3 - a
    if h <= 1:
        return True
    special = next(x for x in small if tree.degree[x] == 3)
    roots = set(tree[special])
    deg = {y: tree.degree[y] - int(y in roots) for y in large}
    if delta == 1:
        clique = exterior.size() == (a - 1) * (a - 2) // 2
        return (
            h == 2
            and all(deg[y] == 1 for y in large - roots)
            and (clique or all(deg[y] <= 1 for y in roots))
        )
    if sum(d * (d - 1) for _, d in red.degree) != h * (h - 1):
        return False
    centers = {y for y in large if deg[y] == a - 1}
    if not centers:
        return False
    level = 1 if centers & roots else 2
    if level == 2 and delta > 2:
        return False
    return all(counts[w] >= level for u, d in red.degree if d >= 2 for w in red[u])
