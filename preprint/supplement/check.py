"""Finite tests for M1--M3 and H1--H3. Python 3.10+, no imports from other rounds."""
from collections import Counter
from itertools import combinations_with_replacement as cwr, product
from math import comb
from fractions import Fraction as F
import json

def det(a,b):
    return a[0]*b[1]-a[1]*b[0]

def tables(L,p):
    out=[]
    for j,x in enumerate(L):
        if all(det(x,y)%p for y in L[:j]):
            out.append([v for y in L if (v:=det(x,y)%p)])
    return out

def pair(B,p):
    return sorted(B)==sorted(p-x for x in B)

def interval(B,p):
    # p=5 only: two unsigned labels exchanged by scaling by 2.
    assert p==5
    q=sum(t in (1,4) for t in B)
    return min(q,len(B)-q),max(q,len(B)-q)

def lp(P,B,p):
    # Points (d,u) = length, count at first label, scaled within each source.
    # For each d take the most unbalanced source and all intermediate real counts.
    # With two different lengths this leaves a single interpolation parameter.
    assert p==5
    if not P:return False
    info={}
    for b in P:info[len(b)]=min(info.get(len(b),len(b)),interval(b,p)[0])
    assert len(info)<=2
    # For length D, minimal count h of either label, feasibility is D<=total
    # and h<=smaller capacity, plus D<=degree limit, for the same interpolation.
    d0,d1=min(info),max(info)
    h0,h1=info[d0],info[d1]
    factor=1+len(B)%2
    cap=factor*interval(B,p)[0]
    lim=factor*len(B)-2*(factor-1)
    if d0>lim:return False
    if d0==d1 or h0<=h1:return h0<=cap
    return h0+(h1-h0)*min(F(1),F(lim-d0,d1-d0))<=cap

def brute(L,p,gs):
    # Direct two-residue DP for original product averages, no Fourier reduction
    for g in gs:
        total=0
        for sign in (1,-1):
            hist={(0,0):1}
            for x,y in L:
                z=Counter()
                for (a,b),mass in hist.items():
                    for v,u in enumerate(g):
                        if (w:=1+sign*u):z[(a+v*x)%p,(b+v*y)%p]+=mass*w
                hist=z
            total+=hist[0,0]
        yield F(total,2*p**(len(L)-2))-1,g

def grid():
    p=5
    # all {-1,0,1}-valued functions up to negation and simultaneous dilation
    tests=[g for g in product((-1,0,1),repeat=p)
           if all(g<=tuple(sign*g[t*i%p] for i in range(p))
                  for t in range(1,p) for sign in (1,-1))]
    stats=Counter();examples={};direct=0
    units=range(1,5)
    for X,Y,w,z,h in product(cwr(units,3),cwr(units,2),units,units,(2,3,4)):
        L=[(x,0) for x in X]+[(0,y) for y in Y]+[(w,w),(z,z*h%p)]
        A,V,B,C=tables(L,p)
        P=[b for b in (A,B,C) if pair(b,p)]
        U=[b for b in (A,B,C) if not pair(b,p)]
        if A not in P:branch='short_not_paired'
        elif not all(lp(P,b,p) for b in U):branch='even_fail'
        elif not lp(P,V,p):branch='odd_fail'
        else:branch='positive_%d_long_paired'%(len(P)-1)
        if A in P and len(P)==2:assert lp([A],V,p)
        stats[branch]+=1
        check=branch.startswith('positive') or (A in P and len(P)==1)
        if check:
            best,g=min(brute(L,p,tests))
            direct+=len(tests)
            if branch.startswith('positive'):assert best==0,(L,branch,best,g)
            if best<0:stats['negative_detected_'+branch]+=1
            if branch not in examples or best<0 and examples[branch]['min']=='0':
                examples[branch]=dict(L=L,tables=[A,V,B,C],min=str(best),g=g)
    return dict(grid_size=len(tests),direct=direct,matrices=9600,stats=stats,examples=examples)

def scalar():
    out={}
    for t in [2,4,6]:
        co=[18*comb(t+5,i)+(100*comb(t+5,i-2) if i>2 else 0)
            -25*sum(comb(t,j)*comb(t,i-j) for j in range(1,i,2))
            for i in range(2,t+7,2)]
        assert min(co)>0
        out[t]=co
    return out

def homogeneous():
    # L has one cancelling row. Look for an H3 witness using the quadratic
    # character of a small prime (this is a sign assignment on frequencies).
    p=13
    sq={j*j%p for j in range(1,p)}
    s=[0]+[1 if j in sq else -1 for j in range(1,p)]
    for x in cwr(range(9),6):
        if len(set(x))<6:continue
        L=[(a,a*b) for a,b in zip((1,-1)*3,x)]+[(0,1)]
        T=tables(L,p)
        if len(T)<7:continue
        def term(b,r):
            v=1
            for a in b:v*=s[a*r%p]
            return v
        sig=[term(b,1) for b in T]
        if sum(sig)<0:
            Q=sum(term(b,r) for b in T for r in range(1,p))
            assert Q==(p-1)*sum(sig)
            # independent original-space check: inverse transform of s is
            # a common nonzero real multiple of s; compute on g=s.
            diff,g=next(brute(L,p,[s]))
            assert diff==F(Q,p**3)<0
            return dict(L=L,p=p,signature=sig,Q=Q,delta=str(diff),g=g)
    raise AssertionError

if __name__=='__main__':
    print(json.dumps(dict(scalar=scalar(),H=homogeneous(),M=grid()),indent=2))

