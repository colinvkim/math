"""Compare the reduced list and the closed rules with unrestricted red embeddings."""

from collections import Counter
from itertools import combinations, product

import networkx as nx
from check_small import contains_tree, require, rows
from classification import (
    allowed,
    classify,
    exterior_allows,
    near_allowed,
    occurs,
    parts,
    templates,
)


def complete(red, exterior, contacts):
    full = nx.disjoint_union(red, nx.complement(exterior))
    rename = {u: i for i, u in enumerate(red)}
    full.add_edges_from(
        (len(red) + i, rename[x])
        for i, u in enumerate(exterior)
        for x in red
        if contacts.get(u) != x
    )
    return full


def profiles(z, names):
    """All exterior adjacency matrices and legal assignments of the supplied labels."""
    vertices = tuple(range(-z, 0))
    edges = list(combinations(vertices, 2))
    for flags in product([0, 1], repeat=len(edges)):
        exterior = nx.empty_graph(vertices)
        exterior.add_edges_from(e for e, bit in zip(edges, flags, strict=True) if bit)
        for images in product([None, *names], repeat=z):
            labels = {v: i for v, i in zip(vertices, images, strict=True) if i is not None}
            if any(
                len({labels[v] for v in c if v in labels}) > 1
                for c in nx.connected_components(exterior)
            ):
                continue
            yield exterior, labels


def test_templates():
    counts = Counter()
    atlas = nx.graph_atlas_g()
    interiors = [g for g in atlas if len(g) == 4]
    for n in range(3, 9):
        for tree in nx.nonisomorphic_trees(n):
            a, b = sorted(map(len, nx.bipartite.sets(tree)))
            if a == b or a > 3:
                continue
            counts["trees"] += 1
            size = a + 2 * b - 1
            for exterior, contacts in profiles(a - 1, range(4)):
                patterns = list(templates(tree, exterior, contacts))
                marks = set(contacts.values())
                block_ok = exterior_allows(tree, exterior)
                for active in interiors:
                    red = nx.disjoint_union(active, nx.empty_graph(size - 4))
                    full = complete(red, exterior, contacts)
                    direct = not contains_tree(rows(full), tree)
                    reduced = max(dict(red.degree).values()) < b and not any(
                        occurs(p, red, marks) for p in patterns
                    )
                    data = (tuple(tree.edges), tuple(exterior.edges), contacts, tuple(active.edges))
                    require(direct == reduced, "patterns", data, direct, reduced)
                    counts["accepted" if direct else "rejected"] += 1
                    if active.number_of_edges() == 0:
                        require(direct == block_ok, "exterior obstruction", data)
                        counts["empty"] += 1
                    if b == a + 1:
                        require(near_allowed(tree, red, exterior, contacts) == direct, "near", data)
                        counts["near"] += 1
                    if active.number_of_edges() == 1:
                        blue = nx.complement(full)
                        require(
                            (classify(tree, blue, size + 1) == "block") == direct,
                            "whole coloring",
                            data,
                        )
                        counts["whole"] += 1
    print("Template tests", dict(counts))


def special_cases():
    tree = nx.star_graph(4)
    require(classify(tree, nx.complete_bipartite_graph(4, 4), 9) == "block", "star tie")
    tree = nx.path_graph(7)
    require(classify(tree, nx.complete_bipartite_graph(6, 6), 11) == "split", "odd tie")
    require(classify(tree, nx.complete_graph(12), 11) is None, "cycle present")
    red = nx.empty_graph(10)
    ext = nx.Graph([(-2, -1)])
    require(not allowed(tree, red, ext, {-1: 3, -2: 5}), "two contacts in a component")
    require(allowed(tree, red, ext, {-1: 3, -2: 3}), "common contact")
    red.add_edge(3, 6)
    require(allowed(tree, red, ext, {-1: 3, -2: 3}), "one edge through mark")
    red.add_edge(3, 7)
    require(not allowed(tree, red, ext, {-1: 3, -2: 3}), "two edges in path interior")
    subdivided = nx.Graph([(0, i) for i in range(1, 4)] + [(i, i + 3) for i in range(1, 4)])
    ext.remove_edge(-2, -1)
    require(allowed(subdivided, red, ext, {-1: 6, -2: 7}), "marked leaves")
    require(not allowed(subdivided, red, ext, {-1: 3, -2: 7}), "one leaf unmarked")
    branch = nx.Graph([(0, i) for i in range(1, 5)] + [(i, i + 4) for i in range(1, 5)])
    triangle = nx.disjoint_union(nx.complete_graph(3), nx.empty_graph(10))
    ext = nx.empty_graph([-1, -2, -3])
    require(allowed(branch, triangle, ext, {-1: 0, -2: 1, -3: 2}), "marked triangle")
    require(not allowed(branch, triangle, ext, {-1: 0, -2: 1}), "triangle not fully marked")
    # Several copies are set aside by the disjoint-image cutoff.
    red = nx.disjoint_union_all([nx.path_graph(2) for _ in range(10)])
    require(not allowed(tree, red, nx.empty_graph([-1, -2]), {}), "many disjoint edges")
    strange_names = nx.relabel_nodes(tree, {v: ("vertex", v) for v in tree})
    require(len(parts(strange_names)[0]) == 3, "arbitrary labels")
    require(not allowed(strange_names, red, nx.empty_graph(["A", "B"]), {}), "relabeled input")
    print("Star tie, odd tie, contacts, subdivisions, image cutoff and relabeling passed")


if __name__ == "__main__":
    special_cases()
    test_templates()
