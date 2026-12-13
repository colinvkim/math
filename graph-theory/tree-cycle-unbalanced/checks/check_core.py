"""Test the partition into cores and the effect of extension edges."""

from collections import Counter

import networkx as nx
from check_parameters import branches
from check_patterns import complete
from check_small import contains_tree, require, rows
from classification import bounded_part, free_degree, parts


def actual(tree, red, ext, marks):
    # Pad by more than needed, independently of the cycle threshold.
    full = red.copy()
    full.add_nodes_from(("free", i) for i in range(2 * len(tree)))
    return not contains_tree(rows(complete(full, ext, marks)), tree)


def extensions(core, boundary, r):
    """Fill one or more unused boundary positions with paths and isolated components."""
    new = core.copy()
    for i, v in enumerate(sorted(boundary)):
        for j in range(r - core.degree[v]):
            new.add_edge(v, (i, j, 0))
            if r >= 2:
                new.add_edge((i, j, 0), (i, j, 1))
    new.add_nodes_from(("extra", i) for i in range(r + 1))
    new.add_edges_from((("extra", i), ("extra", j)) for i in range(r + 1) for j in range(i))
    return new


def same_core(first, second):
    return (
        second is not None
        and first[0] == second[0]
        and first[2] == second[2]
        and nx.utils.graphs_equal(first[1], second[1])
    )


def cases():
    for n in range(3, 6):
        yield nx.star_graph(n), nx.empty_graph(), {}
    for left, right in ((0, 3), (1, 2), (2, 2), (2, 3), (3, 4)):
        for contacts in ({}, {-1: 1}):
            yield branches((left, right)), nx.empty_graph([-1]), contacts
    for leaves in ((0, 1, 2), (1, 1, 1), (1, 1, 3), (1, 2, 2)):
        for edge in (True, False):
            ext = nx.empty_graph([-1, -2])
            if edge:
                ext.add_edge(-1, -2)
            for assignment in ({}, {-1: 1}, {-1: 2, -2: 2}):
                yield branches(leaves), ext, assignment
            if not edge:
                yield branches(leaves), ext, {-1: 0, -2: 2}


def check_extensions():
    counts = Counter()
    for tree, ext, contacts in cases():
        small, large = parts(tree)
        require(len(ext) == len(small) - 1 and len(large) > len(small))
        for red in atlas:
            detail = (tuple(tree.edges), tuple(red.edges), tuple(ext.edges), contacts)
            test = free_degree(tree, red, ext, contacts)
            require((test is not None) == actual(tree, red, ext, contacts), "eligibility", detail)
            counts["interiors"] += 1
            if test is None:
                continue
            r, core, boundary = test
            counts[f"free degree {r}"] += 1
            more = extensions(core, boundary, r)
            require(actual(tree, more, ext, contacts), "changed avoidance", detail)
            require(same_core(test, free_degree(tree, more, ext, contacts)), "changed core", detail)
            counts["extensions"] += 1
    require(counts["interiors"] == 41 * 34 and min(counts[f"free degree {i}"] for i in range(5)))
    print("Induced cores and extensions", dict(counts))


def boundary():
    tree = branches((2, 3))
    red = nx.path_graph(5)
    contacts = {-1: 2}
    ext = nx.empty_graph([-1])
    test = free_degree(tree, red, ext, contacts)
    require(test and test[0] == 2 and test[2] == {0, 4})
    cycle = nx.cycle_graph(5)
    require(not same_core(test, free_degree(tree, cycle, ext, contacts)), "changed induced core")
    red.add_edges_from([(0, 5), (4, 5), (5, 6)])
    require(not actual(tree, red, ext, contacts), "cross edges must count in the degree")
    require(free_degree(tree, red, ext, contacts) is None, "invalid extension")
    # Without any high vertex or mark the free region is the entire graph.
    require(len(bounded_part(cycle, set(), 2)[0]) == 0)
    print("Boundary degree and induced-core counterexamples verified")


if __name__ == "__main__":
    atlas = [graph for graph in nx.graph_atlas_g() if len(graph) == 5]
    boundary()
    check_extensions()
