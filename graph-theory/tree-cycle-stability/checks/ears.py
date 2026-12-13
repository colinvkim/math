"""Small-exterior cycle test. Input graph is blue. Correctness assumes red avoids T."""

from dataclasses import dataclass
from itertools import combinations

import networkx as nx


def outside(blue, vertices, side):
    return {v for u in vertices for v in blue[u] if v in side}


def exterior(blue, low):
    """Largest maximizer of twice size minus union of contacts outside low."""
    source, sink = object(), object()
    scale = len(low) + 1
    network = nx.DiGraph()
    network.add_nodes_from([source, sink])
    # The profit (2*scale + 1) per selected vertex breaks ties by size.
    infinity = (2 * scale + 1) * len(low) + 1
    for u in low:
        network.add_edge(source, u, capacity=2 * scale + 1)
        for v in blue[u]:
            if v not in low:
                network.add_edge(u, v, capacity=infinity)
                network.add_edge(v, sink, capacity=scale)
    _, (chosen, _) = nx.minimum_cut(network, source, sink)
    return frozenset(chosen & low)


def coverage(blue, ext):
    """Select pairs of neighbors for exterior vertices. Exponential in the exterior."""
    order = sorted(ext, key=blue.degree)
    active = nx.Graph()
    active.add_nodes_from(set(ext) | {v for u in ext for v in blue[u]})
    done = set()
    best = 0

    def search(i, score):
        nonlocal best
        if score + len(order) - i <= best:
            return
        if i == len(order):
            best = score
            return
        u = order[i]
        done.add(u)
        left = 2 - active.degree[u]
        choices = [
            v for v in blue[u] if v not in done and v not in active[u] and active.degree[v] < 2
        ]
        for pair in combinations(choices, left):
            # Endpoints must be in different path components. Testing before
            # each addition also catches the second edge closing a cycle.
            added = []
            for v in pair:
                if nx.has_path(active, u, v):
                    break
                active.add_edge(u, v)
                added.append((u, v))
            else:
                search(i + 1, score + 1)
            active.remove_edges_from(added)
            if best == len(order):
                break
        if left == 2:
            search(i + 1, score)
        done.remove(u)

    search(0, 0)
    return best


@dataclass(frozen=True)
class Profile:
    low: frozenset
    exterior: frozenset
    contacts: frozenset
    covered: int

    @property
    def defect(self):
        return len(self.exterior) - self.covered


def profile(blue, n, m):
    """Use the original degrees to recover A, Z, C(Z), rho, even for a vacuous cycle."""
    N = len(blue)
    gap = N - m
    if blue.is_directed() or blue.is_multigraph() or nx.number_of_selfloops(blue):
        raise ValueError("Expected a simple graph")
    if n < 2 or 2 * min(N, m) < 7 * n or gap > n // 2 - 2:
        raise ValueError("Outside the density theorem range")
    if gap < 0:
        return Profile(frozenset(), frozenset(), frozenset(), 0)
    cutoff = 3 * gap + min(3 * n, N - n)
    low = frozenset(u for u, degree in blue.degree if 3 * degree <= cutoff)
    if 3 * len(low) >= min(3 * n, N - n):
        raise ValueError("Low-degree bound fails. Check red tree avoidance")
    z = exterior(blue, low)
    marks = frozenset(outside(blue, z, set(blue) - low))
    return Profile(low, z, marks, coverage(blue, z))


def layers(blue, profile, n, degree):
    """Return the three exceptional sets E0, E1, E. None is the infinite case."""
    start = profile.low | profile.contacts
    if degree is None:
        return start, start, start
    red = nx.complement(blue)
    first = start | frozenset(v for v, d in red.degree if d >= 4 * n)
    rest = red.subgraph(set(red) - first)
    last = first | frozenset(v for v, d in rest.degree if d > degree)
    return start, first, last
