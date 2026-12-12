#!/usr/bin/env python3
"""Finite regressions for the exact geometry, nonwrapping grid and two phases."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod
import json
from robust import active, check, evaluate, layout
from sentinel import domains, reduction, tiling

if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")


def summary(I):
    A = sum(map(len,I.allowed.values()))
    s,M = I.s,I.M
    P = 2*s*(s-1)
    assert len(I.sites) == 13*s*s+8*A+P
    assert len(I.clients) == (80+8*M*M)*s*s + 24*A + (M+11)*P+1
    assert I.score == 16*(A+s*s)+4*P
    assert I.D == 1600*(M+1)*10**12*(M*M+1)**8
    assert len(set(I.sites.values()) | set(I.clients.values())) == len(I.sites)+len(I.clients)
    return {"sites":len(I.sites),"clients":len(I.clients),"L":I.score}


def raw_one():
    I = layout(1,1)
    D2 = I.D * I.D
    small,large = Counter(),set()
    for x,y in I.clients.values():
        ds = [(x-a)**2 + (y-b)**2 for a,b in I.sites.values()]
        mask = sum(1<<i for i,d in enumerate(ds) if d<=D2)
        if mask:
            small[mask] += 1
        else:
            large.add(sum(1<<i for i,d in enumerate(ds) if d<=4*D2))
    constraints = sorted(large,key=lambda x:(x.bit_count(),x))
    histogram = Counter()
    phases = {}
    m = len(I.sites)
    for choice in range(1<<m):
        for edge in constraints:
            if choice & edge == edge:
                break
        else:
            score = sum(v for mask,v in small.items() if mask & choice)
            histogram[score] += 1
            if score >= I.score:
                phases[score] = {k for pos,k in enumerate(I.sites) if choice & (1<<pos)}
    best = max(histogram)
    assert best == I.score+1 and histogram[best] == histogram[I.score] == 1
    assert phases[I.score] == {a for a in I.sites if a[0]=='F'}
    assert phases[best] == active(I,{(0,0):(1,1)})
    return {**summary(I),"assignments":1<<m,"feasible":sum(histogram.values()),
            "optimum":best,"at_optimum":histogram[best],"at_fallback":histogram[I.score]}


def compatible(A):
    for (i,j),D in A.items():
        assert D
        for u,v,c in ((i+1,j,0),(i,j+1,1)):
            if (u,v) in A:
                assert min(q[c] for q in D) <= max(q[c] for q in A[u,v])


def monotone(A,z):
    return (z.keys()==A.keys() and all(
        v in A[i,j]
        and ((i+1,j) not in z or v[0]<=z[i+1,j][0])
        and ((i,j+1) not in z or v[1]<=z[i,j+1][1]) for (i,j),v in z.items()))


def enumerate_sources():
    result = Counter()
    for n in range(2,5):
        V = list(range(1,n+1))
        pairs = list(combinations(V,2))
        for r in range(2,n+1):
            for mask in range(1,1<<len(pairs)):
                E = {p for j,p in enumerate(pairs) if mask>>j&1}
                A = domains(n,r,E)
                compatible(A)
                ok = False
                for t in product(V,repeat=r):
                    clique = all(tuple(sorted(pair)) in E for pair in combinations(t,2))
                    assert monotone(A,tiling(n,t)) == clique
                    ok |= clique
                    result['ordered_labels'] += 1
                assert ok == any(set(combinations(W,2)) <= E for W in combinations(V,r))
                result['yes' if ok else 'no'] += 1
    assert result['yes']==96 and result['no']==108
    # Check the endpoint argument without assuming a constant interior.
    for n in range(1,12):
        for l,L,r,R in product(range(1,n+1),repeat=4):
            if n+1-l <= L and r <= n+1-R and l<=r and L<=R:
                assert (l,L)==(r,R) and l+L==n+1
            result['endpoint_tuples'] += 1
    return result


def centers_near(I):
    # Cells of side 2 in physical units: a pair at distance <=2 always
    # differs by at most one in both cell indices, including negative x,y.
    span=2*I.D
    bins=defaultdict(list)
    for k,(a,b) in I.sites.items():
        bins[a//span,b//span].append((k,a,b))
    ds_count=0
    for c,(x,y) in I.clients.items():
        ns=set()
        nl=set()
        for i,j in product(range(-1,2),repeat=2):
            for k,a,b in bins.get((x//span+i,y//span+j),()):
                d=(x-a)**2+(y-b)**2
                ds_count += 1
                if d<=I.D**2:
                    ns.add(k)
                if d<=span**2:
                    nl.add(k)
        assert nl
        assert I.targets[c] == (('small',ns) if ns else ('large',nl))
    return ds_count


def example(triangle):
    E=[(1,2),(2,3)] + ([(1,3)] if triangle else [])
    I = layout(8,9,domains(3,3,E))
    assert I.to_json() == reduction(3,3,E)
    S={k for k in I.sites if k[0] in ('F','G')}
    assert evaluate(I,S) == I.score and len(S)==624
    candidate=active(I,tiling(3,(1,2,3)))
    assert evaluate(I,candidate)==(I.score+1 if triangle else None)
    return {**summary(I),"tested_pairs":centers_near(I),"fallback_support":len(S),
            "active_gain":evaluate(I,candidate),"active_support":len(candidate) if triangle else None}


def main():
    totals=Counter()
    for s,M in product(range(1,4),repeat=2):
        I=layout(s,M)
        summary(I)
        totals.update(check(I))
        totals['layouts']+=1
    assert totals['pairs']==4558278
    # Sparse graph input is renumbered before the polynomial construction.
    assert reduction(2**80,2,[(3,2**80)]) == reduction(2,2,[(1,2)])
    assert reduction(1,1,[])['threshold']==1 and reduction(1,2,[])['threshold']==2
    result={"full_domains":totals,"raw":raw_one(),"grid":enumerate_sources(),
            "path":example(False),"triangle":example(True)}
    print(json.dumps(result,sort_keys=True,indent=2))


if __name__ == '__main__':
    main()
