#!/usr/bin/env python3
"""Recreate the paper's geometry separately, then compare the two encodings.

The first pass constructs the 23-site and 65-probe nominal table from the
formulas and checks all 25 nearby period lifts. The second pass builds exact
rational layouts, checks every site-client distance after clearing denominators,
and compares with the integer generator's complete output and incidence claims.
"""
import ast
import json
import re
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")


def plus(origin, *terms):
    x, y = origin
    for coeff, (u, v) in terms:
        x += coeff * u
        y += coeff * v
    return x, y


def frame(b):
    normal = ((0, 1), (1, 0), (0, -1), (-1, 0))[(b % 8) // 2]
    return normal, (normal[1], -normal[0]), 1 if b % 2 else -1


O = (0, 0)


def block(u, b, normal, tangent):
    v, t, sign = frame(b)
    return plus(u, (normal, v), (sign * tangent, t))


def prototype():
    aps, probes = {O}, {}

    def probe(p, reward, direct, boundary=()):
        row = reward, frozenset(direct), frozenset(boundary)
        assert probes.setdefault(p, row) == row

    probe(O, True, [O])
    for d in range(4):
        v, _, _ = frame(2 * d)
        perp = int(v[0] == 0), int(v[1] == 0)
        rim = plus(O, (290, v))
        bridge = plus(O, (600, v), (-50, perp))
        aps.add(rim)
        probe(rim, True, [rim])
        probe(plus(O, (445, v)), False, [rim, bridge])
        if d < 2:
            aps.add(bridge)
            probe(bridge, True, [bridge])
            probe(plus(O, (600, v), (200, perp)), False, [],
                  [plus(O, (q, v), (200, perp)) for q in (400, 800)])
    for b in range(8):
        v, t, e = frame(b)
        F = block(O, b, 320, 200)
        X = block(O, b, 400, 200)
        R = plus(O, (290, v))
        aps.update([F, X])
        probe(block(O, b, 270, 180), True, [F])
        probe(block(O, b, 300, 200), True, [F], [X])
        probe(block(O, b, 540, 265), False, [X])
        probe(block(O, b, 136, 130), False, [O, F])
        probe(block(O, b, 170, 110), False, [R, F])
        probe(block(O, b, 200, 200), False, [F, block(O, b+e, 320, 200)],
              [X, block(O, b+e, 400, 200)])
        probe(plus(X, (-200, t)), False, [R] if e > 0 else [],
              [block(O, b-1, 400, 200), X])
    assert (len(aps), len(probes)) == (23, 65)
    return aps, probes


def nominal():
    aps, probes = prototype()
    source = (Path(__file__).resolve().parent.parent / "lean" / "DiskTable.lean").read_text()
    declared_sites = ast.literal_eval(source.split("def sites : List Point :=")[1].split("/--")[0].strip())
    declared = {}
    for target, flag, direct, boundary in re.findall(
            r"⟨(\(-?\d+,-?\d+\)),(true|false),(\[[^\]]*\]),(\[[^\]]*\])⟩", source):
        point = ast.literal_eval(target)
        assert point not in declared
        declared[point] = (flag == "true", frozenset(ast.literal_eval(direct)),
                           frozenset(ast.literal_eval(boundary)))
    assert len(declared_sites) == len(aps) and set(declared_sites) == aps
    assert probes == declared
    minima = [10**20] * 3
    counts = Counter()
    checked = 0
    for (x, y), (reward, inside, boundary) in probes.items():
        threshold = 10000 if reward else 40000
        hit, edge = set(), set()
        for a, b in aps:
            ds = []
            for i, j in product(range(-2, 3), repeat=2):
                u, v = a + 1200*i, b + 1200*j
                d = (x - u)**2 + (y - v)**2
                ds.append(d)
                checked += 1
                if not reward:
                    minima[2] = min(minima[2], d - 10000)
                if d < threshold:
                    minima[0] = min(minima[0], threshold - d)
                    hit.add((u, v))
                elif d == threshold:
                    edge.add((u, v))
                else:
                    minima[1] = min(minima[1], d - threshold)
            counts[reward, (min(ds) > threshold) - (min(ds) < threshold)] += 1
        assert hit == inside and edge == boundary
    assert minima == [1244, 196, 2100]
    assert [[counts[r, i] for i in (-1, 0, 1)] for r in (True, False)] == [
        [23, 8, 498], [60, 28, 878]]
    for points in (aps, probes):
        assert min(((a-x+600) % 1200 - 600)**2 + ((b-y+600) % 1200 - 600)**2
                   for a, b in points for x, y in points if (x, y) != (a, b)) >= 72
    assert aps.intersection(probes) == {p for p, (r, inside, _) in probes.items()
                                        if r and inside == {p}}
    for x, y in probes:
        for a, b in aps:
            if (x, y) != (a, b):
                assert (x-a) % 1200 != 0 or (y-b) % 1200 != 0
    return dict(sites=len(aps), probes=len(probes), comparisons=checked, margins=minima)


def rational(s, m, domains):
    H = 10**6 * (m*m + 1)**4
    h = Q(1, H)
    delta, eta = h*h / (100 * (m+1)), 3*h*(m*m+1)
    sites, clients = set(), set()

    def add(dest, point):
        assert point not in dest
        dest.add(point)
        return point

    def nearby(p, count, start=1):
        for i in range(start, start + count):
            add(clients, plus(p, (Q(i, 100000), (1, 0))))

    for tile, domain in domains.items():
        center = plus(O, (12+2*eta, tile))
        nearby(add(sites, center), 16 + int(tile == O))
        for d in range(4):
            v, _, _ = frame(2*d)
            shared = plus(tile, (1, v)) in domains
            nearby(add(sites, plus(center, (Q("2.9"), v))), 4 + 2*int(shared))
            if shared:
                add(clients, plus(center, (Q("4.45"), v)))
            if not shared or d >= 2:
                continue
            perp = int(v[0] == 0), int(v[1] == 0)
            mid = plus(center, (6+eta, v))
            nearby(add(sites, plus(mid, (Q(-1, 2), perp))), 4)
            for j in range(m+1):
                add(clients, plus(mid, (-delta*(j + Q(1, 2)), v), (2, perp)))
        for b in range(8):
            v, t, _ = frame(b)
            X = block(center, b, 4, 2)
            add(sites, block(center, b, Q("3.2"), 2))
            nearby(block(center, b, Q("2.7"), Q("1.8")), 2, 0)
            for a, c in (("5.4", "2.65"), ("1.36", "1.30"), ("1.70", "1.10")):
                add(clients, block(center, b, Q(a), Q(c)))
            for (i, j) in domain:
                u = h * ((i-1)*m + j)
                ell = -v[0]*i - v[1]*j
                z = u*u/4 + delta*ell
                add(sites, plus(X, (u, t), (eta+z, v)))
                for divisor in (8, 16):
                    add(clients, plus(X, (3*u/2, t), (eta+z-1+u*u/8+h*h/divisor, v)))
                add(clients, plus(X, (2*u, t), (eta+z-2+u*u/4+h*h/8, v)))
            J = plus(block(center, b-1, 4, 2), (2, frame(b-1)[1]))
            assert J == plus(X, (-2, t))
            tang = t if b % 2 else plus(t, (1, frame(b-1)[1]))
            for j in range(m*m + 1):
                add(clients, plus(J, ((j + Q(1, 2))*h, tang)))
    assert sites.isdisjoint(clients)
    A = sum(map(len, domains.values()))
    P = 2*s*(s-1)
    assert len(sites) == 13*s*s + 8*A + P
    assert len(clients) == (80 + 8*m*m)*s*s + 24*A + (m+11)*P + 1
    D = 1600*(m+1)*H**2

    def encode(group):
        out = set()
        for x, y in group:
            u, v = Q(x*D), Q(y*D)
            assert u.denominator == v.denominator == 1
            out.add((u.numerator, v.numerator))
        return out
    return D, encode(sites), encode(clients), 16*(A+s*s) + 4*P


def real_layouts():
    from robust import layout
    checks = Counter()
    for s, m, sparse in ((1, 1, False), (1, 2, False), (1, 5, False),
                         (2, 2, False), (2, 4, True), (3, 3, True), (3, 3, False)):
        domains = {tile: [(a, b) for a, b in product(range(1, m+1), repeat=2)
                          if not sparse or a == b or (a + 2*b + sum(tile)) % 4 == 0]
                   for tile in product(range(s), repeat=2)}
        D, sites, clients, baseline = rational(s, m, domains)
        ref = layout(s, m, domains)
        assert ref.D == D and baseline == ref.score
        assert len(sites) == len(ref.sites) and sites == set(ref.sites.values())
        assert len(clients) == len(ref.clients) and clients == set(ref.clients.values())
        assert ref.clients.keys() == ref.targets.keys()
        small, large = D*D, 4*D*D
        for key, (x, y) in ref.clients.items():
            mode, labels = ref.targets[key]
            assert mode in ("small", "large") and labels
            hits = set()
            for a, b in sites:
                d = (x-a)**2 + (y-b)**2
                # Strict margins check all nominal-boundary configurations too.
                assert d != small
                if mode == "large":
                    assert d > small and d != large
                if d < (small if mode == "small" else large):
                    hits.add((a, b))
            assert hits == {ref.sites[i] for i in labels}, key
        checks.update({"instances": 1, "sites": len(sites), "clients": len(clients),
                       "distances": len(sites)*len(clients)})
    return dict(checks)


if __name__ == "__main__":
    print(json.dumps(dict(nominal=nominal(), rational=real_layouts()), sort_keys=True, indent=2))
