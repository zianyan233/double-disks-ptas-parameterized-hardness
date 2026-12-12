#!/usr/bin/env python3
"""Exact integer coordinates, arbitrary-precision checks. Python >=3.10."""
from itertools import product,combinations
from collections import defaultdict, Counter
from dataclasses import dataclass
import json
if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")

def unit(t):
    return [(0,1),(1,0),(0,-1),(-1,0)][t%4]

def mul(k,v):
    return k*v[0],k*v[1]

def add(*args):
    return tuple(map(sum,zip(*args)))

def sub(p,q):
    return p[0]-q[0],p[1]-q[1]

def norm(p):
    return p[0]**2+p[1]**2

def dot(u,v):
    return u[0]*v[0]+u[1]*v[1]

def tile_side(u,d):
    return add(u,unit(d))

def block(d,sign):
    return 2*(d%4)+(sign==1)

def side(b):
    return b//2

def frame(b):
    d=side(b)
    v,t=unit(d),unit(d+1)
    sig=2*(b%2)-1
    return v,t,sig

def label(M,a,b):
    assert 1<=a<=M and 1<=b<=M
    return (a-1)*M+b

@dataclass
class Layout:
    s: int
    M: int
    allowed: dict
    D: int
    sites: dict
    clients: dict
    targets: dict
    links: list
    score: int

    def to_json(self):
        return {'D':self.D,'sites':list(self.sites.values()),
                'clients':list(self.clients.values()),'threshold':self.score+1}

def layout(s,M,allowed=None):
    assert s>=1 and M>=1
    tiles=list(product(range(s),repeat=2))
    if allowed is None:
        allowed={T:list(product(range(1,M+1),repeat=2)) for T in tiles}
    assert set(allowed)==set(tiles)
    N=M*M
    H=10**6*(N+1)**4
    D=1600*(M+1)*H*H
    h=D//H
    delta=16
    eta=3*h*(N+1)
    assert delta*100*(M+1)*H**2==D and D%100000==0
    def base(T):
        return mul(12*D+2*eta,T)
    def offset(T,b,a=4*D,c=2*D):
        v,t,sig=frame(b)
        return add(base(T),mul(a,v),mul(c*sig,t))
    def labels(T,b):
        return [(('S',T,b,label(M,a,c)),a,c) for a,c in allowed[T]]
    A,C,E,L={},{},{},[]
    def site(key,p):
        assert key not in A
        A[key]=p
    def reward(key,p,*aps):
        assert key not in C
        C[key]=p
        E[key]=('small',set(aps))
    def risk(key,p,*aps):
        assert key not in C
        C[key]=p
        E[key]=('large',set(aps))
    def exclusive(key,m):
        for j in range(1,m+1):
            reward(('exclusive',key,j),add(A[key],(j*D//100000,0)),key)
    def link(key,p,P,Q):
        risk(key,p,P,Q)
        L.append((P,Q))
    baseline=0
    for T in tiles:
        assert allowed[T] and len(set(allowed[T]))==len(allowed[T])
        B=('B',T)
        site(B,base(T))
        exclusive(B,16+int(T==(0,0)))
        for d in range(4):
            R=('R',T,d)
            site(R,add(base(T),mul(29*D//10,unit(d))))
            exclusive(R,4+2*int(tile_side(T,d) in allowed))
        for b in range(8):
            v,t,sig=frame(b)
            F=('F',T,b)
            R=('R',T,side(b))
            X=offset(T,b)
            site(F,offset(T,b,32*D//10,2*D))
            for j in (0,1):
                reward(('fall',T,b,j),add(offset(T,b,27*D//10,18*D//10),(j*D//100000,0)),F)
            risk(('force',T,b),offset(T,b,54*D//10,265*D//100),
                 *(key for key,_,_ in labels(T,b)))
            link(('hub',T,b),offset(T,b,136*D//100,130*D//100),B,F)
            link(('spur',T,b),offset(T,b,17*D//10,11*D//10),R,F)
            for key,a,c in labels(T,b):
                q=key[-1]
                w=(c if v[0]==0 else a)
                ell=(-w if sum(v)==1 else w)
                u=h*q
                z=u*u//(4*D)+delta*ell
                site(key,add(X,mul(u,t),mul(z+eta,v)))
                for p in (8,16):
                    y=eta+z-D+u*u//(8*D)+h*h//(p*D)
                    reward(('private',T,b,q,p),add(X,mul(3*u//2,t),mul(y,v)),key,F)
                y=eta+z-2*D+u*u//(4*D)+h*h//(8*D)
                G0=('F',T,(b+sig)%8)
                risk(('lock',T,b,q),add(X,mul(2*u,t),mul(y,v)),key,F,G0)
            baseline+=2+2*len(allowed[T])
            prev=(b-1)%8
            Q=sub(X,mul(2*D,t))
            t0=frame(prev)[1]
            assert Q==add(offset(T,prev),mul(2*D,t0))
            direction=t if t==t0 else add(t,t0)
            for j in range(N+1):
                aps=[key for key,_,_ in labels(T,prev) if key[-1]>j]
                aps+=[key for key,_,_ in labels(T,b) if key[-1]<=j]
                if t==t0: aps.append(R)
                risk(('cycle',T,b,j),add(Q,mul((2*j+1)*h//2,direction)),*aps)
        for d in (0,1):
            U=tile_side(T,d)
            if U not in allowed: continue
            v,e=unit(d),unit(1-d)
            G=('G',T,d)
            site(G,add(base(T),mul(6*D+eta,v),mul(-D//2,e)))
            exclusive(G,4)
            baseline+=4
            for T0,d0 in ((T,d),(U,d+2)):
                link(('bridge',T0,d0),add(base(T0),mul(445*D//100,unit(d0))),('R',T0,d0),G)
            b=block(d,dot(unit(d+1),e))
            b1=block(d+2,dot(unit(d+3),e))
            assert offset(T,b)==add(base(T),mul(4*D,v),mul(2*D,e))
            assert offset(U,b1)==add(base(T),mul(8*D+2*eta,v),mul(2*D,e))
            for j in range(M+1):
                aps=[key for key,a,c in labels(T,b) if (c if d==0 else a)<=j]
                aps+=[key for key,a,c in labels(U,b1) if (c if d==0 else a)>j]
                if not aps:
                    raise ValueError("incompatible neighboring domains")
                risk(('order',T,d,j),add(base(T),mul(6*D+eta-delta*(2*j+1)//2,v),mul(2*D,e)),*aps)
    return Layout(s,M,allowed,D,A,C,E,L,baseline)

def check(L):
    D,A,C,E=L.D,L.sites,L.clients,L.targets
    assert len(set(A.values()))==len(A)
    assert len(set(C.values()))==len(C)
    assert set(A.values()).isdisjoint(C.values())
    assert E.keys()==C.keys()
    small,large=D**2,(2*D)**2
    counts=Counter()
    for key,(x,y) in C.items():
        mode,expected=E[key]
        assert expected
        radius=small if mode=='small' else large
        reached=set()
        for uid,(a,b) in A.items():
            dist=(x-a)**2+(y-b)**2
            if dist<=radius:reached.add(uid)
            if mode=='large' and dist<=small:
                raise AssertionError(('unintended small',key,uid))
        if reached!=expected:
            raise AssertionError((key,mode,'missing',expected-reached,'extra',reached-expected))
        counts[key[0]]+=1
    deg=Counter(t for e in L.links for t in e)
    assert all(deg[k]==2 for k in A if k[0] in ('G','F'))
    assert all(deg[k]==8 for k in A if k[0]=='B')
    assert all(deg[k] in [2,3] for k in A if k[0]=='R')
    assert set(deg)=={k for k in A if k[0]!='S'}
    hit={('B',(0,0))}
    while True:
        next_hit=hit|{v for u,v in L.links if u in hit}|{u for u,v in L.links if v in hit}
        if next_hit==hit:break
        hit=next_hit
    assert hit==set(deg)
    fallback={k for k in A if k[0] in ('F','G')}
    assert len(fallback)==8*L.s**2+2*L.s*(L.s-1)
    assert evaluate(L,fallback)==L.score
    counts.update({'APs':len(A),'clients':len(C),'pairs':len(A)*len(C),'links':len(L.links)})
    return counts

def evaluate(L,S):
    score=0
    for mode,aps in L.targets.values():
        if mode=='small': score+=bool(aps&S)
        elif aps<=S:return None
    return score

def active(L,select):
    S={k for k in L.sites if k[0] in ('B','R') or
       (k[0]=='S' and k[-1]!=label(L.M,*select[k[1]]))}
    return S
