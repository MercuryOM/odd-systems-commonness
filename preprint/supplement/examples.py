"""Exact checks for the printed coefficients and examples. Python 3.10+."""
from fractions import Fraction as F
from itertools import product
from math import prod
from collections import Counter
import json

if not __debug__:
    raise RuntimeError("Run without -O")

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c

def power(n):
    v=[1]
    for _ in range(n):
        v=mul(v,[1,1])
    return v

def scalar(t):
    R=[x if i and i%2==0 else 0 for i,x in enumerate(power(t+5))]
    D=[x if i%2 else 0 for i,x in enumerate(power(t))]
    a,b=mul(R,[18,0,100]),mul(D,D)
    assert len(a)>=len(b)
    for i,x in enumerate(b):
        a[i]-=25*x
    assert not any(a[1::2]) and a[0]==0
    return a[2::2]

def chi(x,p):
    return (0,1,-1)[0 if x%p==0 else (1 if pow(x,(p-1)//2,p)==1 else 2)]

def mod13():
    # Free variables x_2,...,x_6 determine x_1 and x_7 in the original system.
    cols=[(-1,-1),(1,2),(-1,-3),(1,4),(-1,-7)]
    s=[chi(j,13) for j in range(13)]
    total=0
    for xs in product(range(13),repeat=5):
        y,z=((-sum(x*c[j] for x,c in zip(xs,cols)))%13 for j in (0,1))
        vals=[s[x] for x in (y,*xs,z)]
        total+=prod(1+x for x in vals)+prod(1-x for x in vals)
    return F(total,2*13**5)-1

def mod23():
    # Exact arithmetic in Q(sqrt(23)). The two choices of Gauss sum sign
    # are interchanged by simultaneous negation of all solution variables.
    # 64*g(x) = -1 - chi(x)*sqrt(23) for x != 0, and 22 at zero.
    def row(coeffs,sign):
        masses=[(0,0)]*23
        masses[0]=(1,0)
        for c in coeffs:
            nxt=[(0,0)]*23
            for i,(a,b) in enumerate(masses):
                for x in range(23):
                    h=64+sign*(22 if not x else -1)
                    k=-sign*chi(x,23)
                    j=(i+c*x)%23
                    u,v=nxt[j]
                    nxt[j]=(u+a*h+23*b*k,v+a*k+b*h)
            masses=nxt
        return masses
    rational=irrational=0
    for sign in (-1,1):
        X,Y,Z=[row(cs,sign) for cs in ((2,3,6),(-1,2,-2),(1,))]
        for i,(e,f) in enumerate(Z):
            a,b=X[-i]
            c,d=Y[-i]
            u,v=a*c+23*b*d,a*d+b*c
            rational+=u*e+23*v*f
            irrational+=u*f+v*e
    assert irrational==0
    return F(rational,2*23**5*64**7)-1

def proj(L,form):
    a,b=form
    return [a*x+b*y for x,y in L if a*x+b*y]
def unsigned(xs,p):
    return Counter(min(x%p,(-x)%p) for x in xs)
def paired(xs,p):
    return Counter(x%p for x in xs)==Counter(-x%p for x in xs)

def rows():
    X,Y=(1,0),(0,1)
    L=[X]*3+[Y]*2+[(-1,-1),(1,-1)]
    A,V,B,C=[proj(L,h) for h in [(0,1),(1,0),(1,-1),(1,1)]]
    assert paired(A,5) and unsigned(A,5)=={1:4} and unsigned(V,5)=={1:5}
    assert all(not paired(U,5) and unsigned(U,5)=={1:5,2:1} for U in [B,C])
    for u,p in [(2,11),(3,13),(5,23)]:
        L=[X,(-1,0)]*u+[Y,(0,-1)]+[(a,a) for a in range(2,2*u+1)]
        T=proj(L,(1,-1))
        assert paired(T,p) and unsigned(T,p)=={1:2*u+2}
        assert unsigned(proj(L,Y),p)==Counter([1,*range(1,2*u+1)])
        assert unsigned(proj(L,X),p)[1]==2*u
    L=[X,(-1,0)]*2+[(2,0),(-2,0),(0,2),(0,2),(0,-2),(2,-4),(-2,2)]
    for p in (11,13,17,19,23):
        half=pow(2,-1,p)
        assert unsigned(proj(L,(0,half)),p)=={1:4,2:1}
        for h,(a,b) in zip([X,(1,half),(1,1)],[(2,2),(4,1),(2,3)]):
            T=[v for v in proj(L,h) if v%p]
            assert paired(T,p) and unsigned(T,p)=={1:2*a,2:2*b}
    return "ok"

if __name__=="__main__":
    co=[scalar(t) for t in (2,4,6)]
    assert co==[[278,2730,3626,700],[248,5068,13712,8562,900],
                [90,5440,29516,43170,15798,1100]]
    x,y=mod13(),mod23()
    assert x==-F(12,2197) and y==-F(11,4294967296)
    print(json.dumps(dict(scalar=co,p13=str(x),p23=str(y),lists=rows())))


