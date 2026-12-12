#!/usr/bin/env python3
"""Independent exact stress tests for the two blue guards and nearest rewards."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json

if not __debug__:
    raise SystemExit("Do not suppress exact checks")


def add(a,b):
    return a[0]+b[0], a[1]+b[1]


def sub(a,b):
    return a[0]-b[0], a[1]-b[1]


def mul(t,a):
    return t*a[0], t*a[1]


def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]


def det(a,b):
    return a[0]*b[1]-a[1]*b[0]


def ds(a,b):
    v=sub(a,b)
    return dot(v,v)


def turn(a):
    return -a[1], a[0]


def rotate(a,t):
    # Pythagorean parameter: cos(theta)=(1-t^2)/(1+t^2).
    return add(mul((1-t*t)/(1+t*t),a),mul((2*t)/(1+t*t),turn(a)))


counts=Counter()
up=(F(0),F(1))
for q,n,z,w in product([5,7,23],[1,2,4],[F(0),F(1,5),F(-1,5)],
                       [F(0),F(1),F(-2,3),F(243,115)]):
    h=F(1,10000*q*100000*q)
    u=rotate(up,w)
    v=rotate(u,z*h)
    e=turn(v)
    assert dot(u,u)==dot(e,e)==dot(v,v)==1
    center=(F(-103,17),F(7001,3))
    sites=[add(center,mul(i*h/(16*n),e)) for i in range(-n,n+1)]
    # The chain fits one h/4 square about center, even after rotation.
    assert all(ds(center,a)<h*h/64 for a in sites)
    # The last point is a fixed red anchor. The first and the penultimate
    # points are guards. Rewards are at distance exactly one, and no other
    # red site reaches them, including the anchor.
    anchor=sites.pop()
    for i,a in enumerate(sites):
        normal=rotate(v,(-1)**i*h/(256*n))
        p=add(a,normal)
        assert ds(normal,u)<=h*h
        assert ds(a,p)==1 and ds(anchor,p)>1
        assert all(ds(b,p)>1 for j,b in enumerate(sites) if j!=i)
        counts["private_boundary_rewards"]+=1
    for a,b in product(sites,sites):
        if a==b:
            continue
        assert dot(u,sub(b,a))**2 <= 4*h*h*ds(a,b)
        assert det(u,sub(b,a))!=0
        counts["tangent_checks"]+=1
    g0,g1=sites[0],sites[-1]
    for a in sites[1:-1]:
        assert det(u,sub(g0,a))<0<det(u,sub(g1,a))
        for sign,t,depth in product([-1,1],
                [F(0),h/4096,-h/4096,h/128,-h/128,h/32,-h/32,h,-h,5*h,-5*h,F(1,4),F(-1,4)],
                [F(0),h*h/65536,h*h/2048,h*h/128,h/2,h]):
            bearing=rotate(mul(sign,v),t)
            r=2-depth
            p=add(a,mul(r,bearing))
            assert ds(a,p)==r*r<=4
            # A separate permitted blue AP witnesses feasibility of this
            # test and lies farther than one. It is not a member of the
            # reference-red group. Each trial is its own instance.
            blue=add(p,mul(F(3,2),bearing))
            assert 1<ds(p,blue)<=4
            assert min(ds(p,b) for b in sites+[anchor])>1
            counts["hard_contacts"]+=1
            if min(ds(p,g0),ds(p,g1))<=4:
                counts["hit_by_guard"]+=1
                continue
            assert 2-h<r<=2
            assert abs(det(u,bearing))<=4*h
            counts["exposed"]+=1
            counts["exposed_contact" if depth==0 else "exposed_strict"]+=1
            if sign<0:
                counts["exposed_opposite_sign"]+=1
    counts["chains"]+=1

assert counts["hard_contacts"]==counts["exposed"]+counts["hit_by_guard"]
assert 0<counts["exposed_contact"]<counts["exposed"]
assert 0<counts["exposed_opposite_sign"]<counts["exposed"]
assert counts["hit_by_guard"]>0
print(json.dumps(dict(counts),indent=2,sort_keys=True))
