"""Check the path formulas and transversal lifts on finite instances."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def base(q, colors):
    def vertex(x, y):
        return min((x % q, y % q), (-x % q, -y % q))

    vertices = sorted({vertex(x, y) for x, y in product(range(q), repeat=2)
                       if x or y})
    require(len(vertices) == (q*q-1)//2, "order")

    def det(u, v):
        return (u[0]*v[1]-u[1]*v[0]) % q

    def lin(u, a, v, b):
        return vertex(a*u[0]+b*v[0], a*u[1]+b*v[1])

    adj = {x: {y for y in vertices if det(x, y) in (1, q-1)} for x in vertices}
    ns = next(i for i in range(1, q) if i not in {a*a % q for a in range(q)})
    level = {x: (x[0]**2-ns*x[1]**2) % q for x in vertices}
    for row in adj.values():
        require(len(row) == q, "base degree")
        require(max(Counter(level[z] for z in row).values()) <= 2, "quadratic")
    minimum, proper = q, q
    examples = {}
    for x, y in combinations(vertices, 2):
        d = det(x, y)
        if d:
            sign = 1 if (1+d) % q else -1
            for_b = lambda i: (1+sign*d)*pow(i*d*d, -1, q)
            u = pow(d, -1, q)
            pairs = [(lin(x, i, y, u), lin(x, u, y, for_b(i))) for i in range(1, q)]
            both = adj[x] & adj[y]
            pairs = [(a, b) for a, b in pairs if a not in both and b not in both]
        else:
            z = next(p for p in vertices if det(x, p) == 1 or det(x, p) == q-1)
            if det(x, z) != 1:
                z = (-z[0], -z[1])
            c_inv = pow(det(y, z), -1, q)
            pairs = [(lin(x, i, z, 1), lin(x, i*c_inv-1, z, c_inv)) for i in range(q)]
        used = {x, y}
        good = []
        for u, v in pairs:
            require(len({u, v}-used) == 2 and u in adj[x] and v in adj[y] and v in adj[u],
                    ("bad path", q, x, y, u, v))
            used.update((u, v))
            cols = tuple(1+(level[i]+level[j]) % colors for i, j in [(x,u), (u,v), (v,y)])
            if cols[0] != cols[1] != cols[2]:
                good.append((u, v, cols))
        minimum, proper = min(minimum, len(pairs)), min(proper, len(good))
        examples.setdefault(d, (x, y, good))
    require(minimum >= q-5 and proper >= q-5-4*((q+colors-1)//colors), "loss")
    print("q", q, "endpoint pairs", comb(len(vertices), 2),
          "minimum paths", minimum, "proper", proper)
    return examples


class System:
    def __init__(self, s, keep):
        self.s, self.keep = s, keep
        self.labels = [(u, v, i, j) for u, v, i, j in product(range(s), repeat=4)
                       if (i+j) % s in keep]
        require(len(self.labels) == s**3*len(keep), "label count")
        self.color = range(1, s)
        self.parts = {e: defaultdict(list) for e in self.color}
        for e in self.color:
            for x in self.labels:
                self.parts[e][self.pi(e, x)].append(x)
            require(len(self.parts[e]) == s*s and
                    all(len(b) == s*len(keep) for b in self.parts[e].values()), "blocks")

    def pi(self, e, x):
        u, v, i, j = x
        return (u+e*i) % self.s, (v+pow(e, -1, self.s)*j) % self.s

    def related(self, e, x, y):
        s = self.s
        a, b = sum(x[2:]) % s, sum(y[2:]) % s
        i, j = self.pi(e, x)
        k, l = self.pi(e, y)
        if (i, j) == (k, l):
            return True
        if (a+b) % s:
            return False
        displacement = (j-l)*e % s
        return (i-k-e*displacement) % s == 0 and (displacement-a) % s not in self.keep

    def row(self, e, x):
        s = self.s
        i, j = self.pi(e, x)
        a = sum(x[2:]) % s
        out = set(self.parts[e][i, j])
        for z in set(range(s))-self.keep:
            block = self.parts[e][(i-e*(a+z)) % s, (j-pow(e, -1, s)*(a+z)) % s]
            out.update(y for y in block if (sum(y[2:])+a) % s == 0)
        return out

    def test(self):
        for e in self.color:
            rows = {x: self.row(e, x) for x in self.labels}
            for x, row in rows.items():
                require(len(row) == self.s**2, "row size")
                require(all(x in rows[y] for y in row), "symmetry")
                if self.s <= 5:
                    require(row == {y for y in self.labels if self.related(e, y, x)},
                            "direct comparison")
                for f in self.color:
                    if f != e:
                        require(len({self.pi(f, y) for y in row}) == len(row),
                                ("projection", self.s, e, f, x))

    def match(self, x, y, e, f, g, single):
        left, right = self.row(e, x), self.row(g, y)
        mates = {self.pi(f, b): b for b in right}
        paths = []
        used = set()
        for a in sorted(left):
            b = mates[self.pi(f, a)]
            require(self.related(e, x, a) and self.related(g, b, y)
                    and self.related(f, a, b), "lifted edges")
            require(a not in used and b not in used if single else b in right, "reuse")
            used.update((a, b))
            right.remove(b)
            paths.append((a,b))
        require(len(paths) == self.s**2 and not right, "bijection")
        return paths


def test_lift(examples):
    s = 11
    model = System(s, {0, 1, s-1})
    count = 0
    for d, (x, y, good) in examples.items():
        i = model.labels[d]
        j = model.labels[-1-2*d]
        used = set()
        for u, v, (e,f,g) in good:
            for a, b in model.match(i, j, e, f, g, False):
                require((u,a) not in used and (v,b) not in used, "disjoint paths")
                used.update(((u,a), (v,b)))
                count += 1
        require(len(used) == 2*len(good)*s*s, "lift size")
        for e in range(1, s-1):
            model.match(i, j, e, s-1, e, True)
    print("lifted disjoint routes", count, "base determinant cases", len(examples))


if __name__ == "__main__":
    for prime in [5, 7, 11, 13, 17]:
        base(prime, 9)
    test_lift(base(19, 9))
    for prime in [3, 5, 7]:
        cases = 0
        for size in range(1, (prime+1)//2+1):
            for reps in combinations(range((prime+1)//2), size):
                keep = set(reps) | {-a % prime for a in reps}
                obj = System(prime, keep)
                obj.test()
                cases += len(obj.labels)*(prime-1)
        print("s", prime, "symmetric subsets, colors and labels", cases)
