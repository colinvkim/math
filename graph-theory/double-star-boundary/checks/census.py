"""Verify the eight-position inequality by enumerating all permutations directly.

Run from the paper directory with python3 checks/census.py checks/boundary.json.gz.
Use --dump /path/for/per-orbit-results.tsv for an optional full list.
The C++17 helper needs only the standard library and 128-bit integers in
Clang or GCC. The compiler path is selected by the CXX environment variable.
No external Python packages are used.
"""

import argparse
import gzip
import hashlib
import itertools
import json
import os
import subprocess
import tempfile
from collections import Counter
from functools import cache
from pathlib import Path


def check(test, msg):
    if not test:
        raise ValueError(msg)


def length(n):
    return n * (n - 1) // 2


def bit(i, j):
    return 1 << (length(max(i, j)) + min(i, j))


@cache
def sizes(t, u):
    # Enumerate flags independently of the integer scorer to check total mass.
    remaps = []
    for free in itertools.permutations(range(t, t + u)):
        labels = (*range(t), *free)
        remaps.append(
            [bit(labels[i], labels[j]) >> length(t) for j in range(t, t + u) for i in range(j)]
        )
    tally = Counter(
        min(sum(1 << i for i, w in enumerate(b) if w & m) for b in remaps)
        for m in range(1 << (length(t + u) - length(t)))
    )
    return [tally[key] for key in sorted(tally)]


def square(B, counts):
    check(type(B) is list and len(B) > 0, "missing integer factor")
    res = 0
    for row in B:
        check(type(row) is list and len(row) == len(counts), "wrong rank count")
        check(all(type(x) is int for x in row), "unknown matrix entry")
        res += sum(v * c for v, c in zip(row, counts, strict=True)) ** 2
    return res


def prepare(data):
    mult = data["multiplier"]
    check(type(mult) is int and mult > 0, "invalid multiplier")
    entries = data["rows"]
    check(type(entries) is list, "rows")
    distinguished = set()
    expected = 0
    blocks = [f"{len(entries)} {mult}"]
    for k, t, a, marks, B in entries:
        check(type(k) is int and k == 8, "order")
        check(type(t) is int and t in (4, 5, 7), "wrong root count")
        check(type(a) is int and 0 <= a < 1 << length(t), "root mask")
        check(type(marks) is list and len(marks) == (k - t) % 2, "invalid test")
        m = marks[0] if marks else []
        check(type(m) is list and (not marks or len(m) in (1, 2)), "test size")
        check(all(type(i) is int and 0 <= i < t for i in m), "test endpoints")
        check(len(m) == len(set(m)), "repeated endpoint")
        u = (k - t) // 2
        i, j = (m + [-1, -1])[:2]
        arg = f"{t} {a} {len(m)} {i} {j}"
        if len(m) == 1:
            hits, misses = -11, 10
        elif len(m) == 2:
            misses = -2 if a & bit(*m) else -6
            hits = 21 + misses
        else:
            hits = misses = 1
        if u:
            counts = sizes(t, u)
            gram = mult * square(B, counts)
            blocks.append(arg + f" {len(B)} {len(counts)}")
            blocks.extend(" ".join(map(str, row)) for row in B)
        else:
            check(type(B) is int and B >= 0, "invalid scalar term")
            if B:
                distinguished.add((a, tuple(m)))
            gram = B
            blocks.append(arg + f" 1 1 {B}")
        # Sum over all labeled graphs analytically. Root edges are fixed.
        rem = length(k) - length(t) - 2 * (length(t + u) - length(t)) - len(m)
        expected += gram * (hits + ((1 << len(m)) - 1) * misses) * (1 << rem)
    check({(0, (0,)), (bit(0, 1), (0, 2))} <= distinguished, "missing test for equality")
    return ("\n".join(blocks) + "\n").encode(), expected


def run(args):
    path = Path(args.certificate)
    blob = path.read_bytes()
    print("sha256", hashlib.sha256(blob).hexdigest())
    data = json.loads(gzip.decompress(blob) if blob.startswith(b"\x1f\x8b") else blob)
    prepared, expected = prepare(data)
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "census"
        source = Path(__file__).with_name("census.cpp")
        subprocess.run(
            [os.environ.get("CXX", "c++"), "-std=c++17", "-O3", "-o", str(exe), str(source)],
            check=True,
        )
        records = subprocess.run(
            [str(exe)], input=prepared, stdout=subprocess.PIPE, check=True
        ).stdout
    isol = set()
    kg = set()
    classes = []
    for row in records.splitlines():
        g, aut, bad, supported, s = map(int, row.split())
        check(aut > 0 and s % aut == 0, "wrong orbit size")
        if bad:
            isol.add(g)
        if supported:
            kg.add(g)
        classes.append((g, aut, s, bad, supported))
    check(sum(v // a for g, a, v, b, p in classes) == expected, "wrong labeled total")
    print("labeled total verified", expected)
    if args.dump:
        with Path(args.dump).open("x") as out:
            for row in classes:
                print(*row, sep="\t", file=out)
    vals = {g: v for g, aut, v, bad, supported in classes}
    zeros = {g for g, v in vals.items() if not v}
    print(
        "classes",
        len(vals),
        "zeros",
        len(zeros),
        "positive",
        sum(v > 0 for v in vals.values()),
        "isolated triangle",
        len(isol),
        "wrong support",
        len(kg ^ zeros),
    )
    print("sum", sum(vals.values()))
    digest = hashlib.sha256("".join(f"{v}\n" for v in sorted(vals.values())).encode()).hexdigest()
    print("orbit totals sha256", digest)
    print("maximum", max(vals.values()))
    print("largest isolated triangle", max(vals[g] for g in isol))
    largest = max(v for v in vals.values() if v < 0)
    masks = sorted(g for g, v in vals.items() if v == largest)
    print("largest negative", largest)
    print("minimizing mask", masks[0], "number of maximizing orbits", len(masks))
    check(len(vals) == 12346 and len(zeros) == 612 and zeros == kg, "wrong equality classes")
    check(max(vals.values()) == 0 and not zeros.intersection(isol), "wrong signs")
    print("verified")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("certificate")
    p.add_argument("--dump")
    run(p.parse_args())
