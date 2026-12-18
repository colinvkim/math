"""Cross-check the residue computation and the witnesses from §11.

Use the packed local order as a function of the local cap for the second
calculation. Construct the joins on their 100-vertex quotients, with
positive integer class sizes. The offset calculation shifts by 100 classes
per group per period; the check does not estimate the stability threshold.
"""

from itertools import combinations

from check_integer import TABLE, graph, require, witnesses


def local_size(b):
    lo = (100*b + 77)//78
    hi = (100*b + 84 + 77)//78
    return next(z for z in range(lo, hi+1) if 78*z >= 100*b + TABLE[(z-b) % 22])


def formula(cap, j):
    m, a = divmod(cap, 100*j-78)
    b = max(b for b in range(78) if j*local_size(b)-b <= a)
    return cap + 78*m + b, 100*m + local_size(b)


def direct(cap, j, local):
    # At a target B the local cap u needs packed order at least u+B.
    # Given the least u, other vertices can all be added to one group.
    best = 0
    for u in range(cap+1):
        max_b = local[u] - u
        # j(u+B) <= cap+B
        if j == 1:
            b = max_b
        else:
            b = min(max_b, (cap-j*u)//(j-1))
        best = max(best, cap+b)
    return best


def check_group(adj, sols, v, b):
    u = v-b
    m, a = divmod(u, 22)
    x = [v0+m for v0 in sols[a]]
    x[0] -= sum(x)-v
    require(sum(x) == v and min(x) > 0, "positive sizes")
    require(max(sum(x[i] for i in row) for row in adj) <= u, "degree")
    w = 78*v - 100*b
    require(w >= 0, "slack")
    # Check the entire union calculation on the expanded graph, using twins.
    pairs = ((i, k) for i, k in combinations(range(100), 2) if k not in adj[i])
    minimum = min(sum(x[h] for h in adj[i] & adj[k]) for i, k in pairs)
    same = min(sum(x[h] for h in row) for row in adj)
    require(78*(v-min(minimum, same)) <= 94*b+22*w, "union")


def main():
    adj = graph()
    sols = witnesses(adj)
    # A fixed translate of the signed witnesses, large enough for the checks.
    m = 24
    local = [(100*u - TABLE[u % 22])//22 for u in range(222*(m+1)+1)]
    checked = set()
    for j, expected in ((1, (84, 0, 84, 84)), (2, (324, 2, 162, 240)),
                        (3, (564, 4, 240, 396))):
        k = 100*j-78
        rows = []
        for cap in range(k*m, k*(m+1)):
            n, v0 = formula(cap, j)
            b = n-cap
            require(n == direct(cap, j, local), "order")
            require(formula(cap+k, j) == (n+100*j, v0+100), "translation")
            require(formula(cap+1, j)[0] >= n+1, "increase")
            require(j*v0 <= n and local[v0-b-1] < v0-1, "local minimum")
            high = n-(j-1)*v0
            for v in range(v0, high+1):
                if (v, b) not in checked:
                    check_group(adj, sols, v, b)
                    checked.add((v, b))
            rows.append((100*j*cap-k*n, n-j*v0, 78*((n+j-1)//j)-100*b, 78*high-100*b))
        require(tuple(map(max, zip(*rows))) == expected, "extrema")
        print(j, "groups,", k, "residues, maxima", *expected)
    print("distinct group checks", len(checked))


if __name__ == "__main__":
    main()
