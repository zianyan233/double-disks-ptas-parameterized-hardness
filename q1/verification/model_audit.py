#!/usr/bin/env python3
"""Exact original objective and local filters via small complete colorings.

All one-dimensional coordinates are quarter units. The two-dimensional
instances use y=0. Duplicates are labeled separately. No graph solver, DP
nor project imports are used.
"""
from itertools import combinations_with_replacement, product
from collections import Counter
import json

if not __debug__:
    raise SystemExit("Run without -O")


def masks(sites, clients, r):
    return [sum(1 << i for i,x in enumerate(sites) if abs(x-p)<=4*r)
            for p in clients]


def value(red):
    # The disjunction is the physical condition, not the classification
    # into tests/rewards. Deleted and kept incidences are not used.
    if any(not ((a & red) or (b & ~red)) for a,b in zip(near,far)):
        return -1
    return sum(bool(a & red) for a in near)


def union(xs):
    m=0
    for x in xs:
        m|=x
    return m


def contacts(xs,color):
    return sum(1 << j for j,a in enumerate(xs) if a & color)


def solve(sites,clients):
    global near,far
    near=masks(sites,clients,1)
    far=masks(sites,clients,2)
    full=(1 << len(sites))-1
    tests=[b for a,b in zip(near,far) if a==0]
    counts["instances"]+=1
    scored={}
    for a in range(full+1):
        counts["physical_assignments"]+=1
        # Exact reduction of physical coverage to residual tests.
        ok=all(b & ~a for b in tests)
        assert (value(a)>=0)==ok
        if ok:
            scored[a]=value(a)
            assert scored[a]==contacts(near,a).bit_count()
    assert bool(scored)==all(far)
    if not scored:
        counts["infeasible"]+=1
        return {}
    counts["feasible"]+=1
    optimum=max(scored.values())
    for a,g in scored.items():
        if g!=optimum:
            continue
        counts["optima"]+=1
        # F=fixed red, G=guessed blue, E=passes directional and mesh
        # conditions, B=forced blue unless it has no residual test.
        for pattern in product("FGEB",repeat=len(sites)):
            f,u,e=(sum(1<<i for i,c in enumerate(pattern) if c==z)
                   for z in "FGE")
            if f & ~a:
                continue
            open_union=union(b for b in tests if not b & u)
            fixed=f | (full & ~u & ~open_union)
            free=e & open_union
            forced=full & ~(free|fixed)
            assert u & ~forced==0 and not (fixed & free)
            transformed=fixed | (free & a)
            assert 0<=value(transformed)<=optimum
            # A residual compulsory request retains an original blue AP.
            assert all(b & forced or (b & free & ~a) for b in tests)
            # Charge each reference gain to its closest red site with a
            # deterministic label tie-break, even at duplicate locations.
            old=contacts(near,a)
            new=contacts(near,transformed)
            for j,b in enumerate(near):
                if (old & ~new) >> j & 1:
                    i=min((i for i in range(len(sites)) if (b & a) >> i & 1),
                          key=lambda i:(abs(sites[i]-clients[j]),i))
                    assert (forced >> i) & 1
                    counts["charged_losses"]+=1
            counts["branches"]+=1
    return scored


counts=Counter()
sample=solve([0,-14,14],[0,-4,4,-7,7,-14,14])
assert sample=={0:0,1:3,2:1,4:1,6:2}
pool=(-14,-8,-4,0,4,8,14)
for n in range(5):
    for sites in combinations_with_replacement(pool,n):
        for clients in [(0,-4,4,-7,7,-14,14),(-8,0,0,8),(-6,-2,0,5,10),(-7,7,0),()]:
            solve(sites,clients)
            if len(set(sites))<n:
                counts["duplicate_site_inputs"]+=1
assert counts["charged_losses"]>0
print(json.dumps({"checks":dict(counts),"fixture":{str(k):v for k,v in sample.items()}},
                 indent=2,sort_keys=True))
