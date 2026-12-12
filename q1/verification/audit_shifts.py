#!/usr/bin/env python3
"""Finite hostile replay of discrete shifts, heavy sites, and label charging.

No geometric inference about uncharged rewards is made here.  The test assigns
one owner per client and drops every client whose owner is in any chosen bad
set, a worst case for this part of the proof. All comparisons are exact.
"""
from functools import lru_cache
from itertools import combinations, product
from random import Random
import json

if not __debug__:
    raise SystemExit("Run without -O: this audit uses executable assertions.")

rng = Random(2520101)
stats = dict(outer_probes=0, angular_probes=0, lattice_probes=0, top_cases=0,
             guard_sets=0, complete_chains=0, active_chains=0, labels=0,
             guard_losses=0, angle_losses=0, lattice_losses=0, empty_after_guard=0)


def protect(S, w, q, G):
    return set(sorted(S, key=lambda s: (-w[s], s))[:2*q*G])


def top_test(n, q, G, w):
    S = set(range(n))
    T = protect(S, w, q, G)
    assert len(T) == min(n, 2*q*G)
    stats["top_cases"] += 1
    for j in range(min(len(S-T), 2*G) + 1):
        for D in combinations(sorted(S-T), j):
            assert q*sum(w[i] for i in D) <= sum(w)
            stats["guard_sets"] += 1


def strip_hits(q, z):
    # Coordinate is z/100. Direct modulo, not the lifted window formula.
    L = 12*q
    out = {i for i in range(L) if (z-100*i) % (100*L) >= 100*(L-5)}
    assert len(out) == 5
    stats["outer_probes"] += L
    return out


@lru_cache(None)
def angle_band(u, d):
    # |uπ + d/100| <= 1 via 3 < π < 4. Equality when u=0 is exact.
    lo, hi = sorted((300*u + d, 400*u + d))
    if lo >= -100 and hi <= 100:
        return True
    if hi < -100 or lo > 100:
        return False
    raise ArithmeticError("π enclosure insufficient for this comparison")


def angle_hits(q, loc):
    # θ = (kπ + d/100)/(mJ), and mJ * 100h = 1 exactly.
    J, m = 100*q, 100000*q
    k, d = loc
    assert 100*m*J == 10000*q*m and abs(d) <= 110
    hits = set()
    for i in range(J):
        # The two bounding integer translates around k suffice. All
        # farther translates differ by >= J steps, so 3J - 1.1 > 1.
        u = (k-i) % J
        if angle_band(u, d) or angle_band(u-J, d):
            hits.add(i)
    assert len(hits) <= 2
    stats["angular_probes"] += J
    return hits


def lattice_hits(q, z):
    # The coordinate is z/(100*16*J), period 1/16; gap is 10/m.
    J, m = 100*q, 100000*q
    hits = set()
    for i in range(J):
        u = (z-100*i) % (100*J)
        if min(u, 100*J-u)*m <= 10*100*16*J:
            hits.add(i)
    assert len(hits) <= 1
    stats["lattice_probes"] += J
    return hits


def best(S, w, L, hits):
    costs = [0]*L
    for s in sorted(S):
        for j in hits[s]:
            costs[j] += w[s]
    i = min(range(L), key=costs.__getitem__)
    bad = {s for s in sorted(S) if i in hits[s]}
    assert sum(w[s] for s in bad) == costs[i]
    assert L*costs[i] <= sum(costs)
    return i, bad


def chain(q, G, n, trial):
    J, L = 100*q, 12*q
    nodes = set(range(n))
    w = [rng.randrange(21) if trial else 1 for _ in nodes]
    owners = [s for s in sorted(nodes) for _ in range(w[s])]
    def mass(D):
        return sum(w[s] for s in D)
    def tile():
        return {s: strip_hits(q, 100*rng.randrange(-3*L,3*L) +
                             rng.choice((-1, 0, 1, 0))) for s in sorted(nodes)}
    _, ox = best(nodes, w, L, tile())
    _, oy = best(nodes, w, L, tile())
    S = nodes - (ox | oy)
    assert q*mass(ox | oy) <= mass(nodes)
    T = protect(S, w, q, G)
    if not G:
        assert not S
    buckets = [[] for _ in range(G)]
    for s in sorted(S-T):
        buckets[rng.randrange(G)].append((rng.randrange(5), s))
    D = set()
    for B in buckets:
        if B:
            D.update((min(B)[1], max(B)[1]))
    assert len(D) <= 2*G and D.isdisjoint(T)
    assert q*mass(D) <= mass(S)
    A = S - (T | D)
    stats["empty_after_guard"] += int(not A)
    stats["active_chains"] += int(bool(A))
    # Even when protecting most sites, force the angular and lattice
    # averaging routines to see the entire pre-protection set S.
    rank = {s:t for t,s in enumerate(sorted(S))}
    ang = {s: angle_hits(q, (rank[s] - 2*J, rng.choice((-101,-100,-99,0,99,100,101))
                             if trial else 0)) for s in sorted(S)}
    a, bad_a = best(S,w,J,ang)
    assert q*mass(bad_a) <= mass(S)
    def axis():
        return {s: lattice_hits(q, 100*(rank[s]-2*J+a) +
                                (rng.choice((-17,-16,-15,0,15,16,17)) if trial else 0))
                for s in sorted(S)}
    _, bx = best(S,w,J,axis())
    _, by = best(S,w,J,axis())
    assert q*mass(bx | by) <= mass(S)
    dropped = D | bad_a | bx | by
    kept = [r for r, s in enumerate(owners) if s in S and s not in dropped]
    assert len(kept) == mass(S) - mass(dropped)
    assert q*len(kept) >= (q-3)*mass(S)
    assert q*len(kept) >= (q-4)*len(owners)
    stats["complete_chains"] += 1
    stats["labels"] += len(owners)
    stats["guard_losses"] += mass(D)
    stats["angle_losses"] += mass(bad_a)
    stats["lattice_losses"] += mass(bx | by)


def run():
    for w in product(range(4), repeat=6):
        for q, G in ((1,0),(1,1),(2,1),(1,2),(5,1)):
            top_test(6,q,G,w)
    for q in (5,6,10,17):
        for G in (1,2,4):
            n = 2*q*G + 5
            for _ in range(16):
                top_test(n,q,G,[rng.randrange(10) for _ in range(n)])
        for G in (0,1,2,5):
            for n in ((0,) if G == 0 else (1, 2*q*G, 2*q*G+3, 6*q*G)):
                chain(q,G,n,1)
        # Exact tangencies, just inside and outside, and negative periods.
        J = 100*q
        for k in (-J-1,-1,0,J,3*J+1):
            for d in (-101,-100,-99,0,99,100,101):
                assert angle_hits(q,(k,d)) == ({k%J} if abs(d)<=100 else set())
            for d in (-17,-16,-15,0,15,16,17):
                assert lattice_hits(q,100*k+d) == ({k%J} if abs(d)<=16 else set())
    for q in (5,7):
        chain(q,3,150*q,0)  # all shift residues have positive weight
    assert min(stats["guard_losses"],stats["angle_losses"],stats["lattice_losses"]) > 0
    print(json.dumps(stats,sort_keys=True,indent=2))


if __name__ == "__main__":
    run()
