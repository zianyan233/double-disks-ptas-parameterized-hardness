#!/usr/bin/env python3
"""Read a 1-based simple graph on stdin; output an exact scaled double-disk instance.

The result contains integer coordinates, a common denominator D and the
target gain. The original graph has an r-clique iff gain >= threshold.
All coordinates are integers divided by D; use closed radii 1 and 2.
Trivial source cases use a fixed two-point instance with optimum 1.
"""
from itertools import product
import json
import sys
from robust import layout


def domains(n, r, edges):
    """Nonwrapping ordered grid; (x,y) increases towards the right and up."""
    s = 2*r+2
    M = r*n
    E = {(a,b) for u,v in edges for a,b in ((u,v),(v,u))}
    span = range(1, n+1)
    full = list(product(span, repeat=2))
    diagonal = [(a,a) for a in span]
    edge = sorted(E)

    def boundary(i, high):
        pair, companion = divmod(i-1, 2)
        return [(a,pair*n + (a if bool(companion) != high else n+1-a))
                for a in span]

    A = {}
    for x,y in product(range(s), repeat=2):
        end_x = x in (0,s-1)
        end_y = y in (0,s-1)
        if end_x and end_y:
            A[x,y] = [(M if x else 1, M if y else 1)]
        elif end_x:
            A[x,y] = boundary(y, bool(x))
        elif end_y:
            A[x,y] = [(b,a) for a,b in boundary(x, bool(y))]
        elif x % 2 and y % 2:
            A[x,y] = diagonal if x == y else edge
        else:
            A[x,y] = full
    return A


def tiling(n, clique):
    """Extend an ordered clique to a full table of pairs."""
    r = len(clique)
    s, M = 2*r+2, r*n

    def track(x,y):
        if y in (0,s-1):
            if x in (0,s-1):
                return M if x else 1
            col, companion = divmod(x-1, 2)
            u = clique[col] if not companion else n+1-clique[col]
            return col*n + (u if bool(companion) != bool(y) else n+1-u)
        row, companion = divmod(y-1, 2)
        return clique[row] if not companion else n+1-clique[row]

    return {(x,y):(track(x,y),track(y,x)) for x,y in product(range(s),repeat=2)}


def reduction(n, r, edges):
    if type(n) is not int or n < 0 or type(r) is not int or r < 0:
        raise ValueError("n and r must be nonnegative integers")
    E = set()
    for a,b in edges:
        if type(a) is not int or type(b) is not int or not (1 <= a <= n and 1 <= b <= n) or a == b:
            raise ValueError("edges must be pairs of distinct vertices in [1,n]")
        E.add((min(a,b),max(a,b)))
    V = sorted({x for e in E for x in e})
    if r < 2 or r > len(V):
        yes = r == 0 or (r == 1 and n >= 1)
        return {"D":2,"sites":[(0,0)],"clients":[(1,0)],"threshold":1 if yes else 2}
    names = {v:i+1 for i,v in enumerate(V)}
    edges = sorted((names[a],names[b]) for a,b in E)
    n = len(V)
    return layout(2*r+2, r*n, domains(n,r,edges)).to_json()


if __name__ == "__main__":
    spec = json.load(sys.stdin)
    out = reduction(spec["n"], spec["r"], spec["edges"])
    json.dump(out, sys.stdout, separators=(",",":"))
    print()
