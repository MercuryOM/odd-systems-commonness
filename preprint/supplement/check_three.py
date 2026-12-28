"""Independent finite checks for D. All complex arithmetic uses Gaussian integers."""
from itertools import product,combinations_with_replacement as cwr
from fractions import Fraction as F
from collections import Counter
import json
from check import pair

def solve(matrix):
    a=[row[:] for row in matrix]
    for i in range(len(a)):
        k=next(j for j in range(i,len(a)) if a[j][i])
        a[i],a[k]=a[k],a[i]
        a[i]=[v/a[i][i] for v in a[i]]
        for j in range(len(a)):
            if i!=j and a[j][i]:
                a[j]=[x-a[j][i]*y for x,y in zip(a[j],a[i])]
    return [row[-1] for row in a]

def mul(z,w):
    a,b=z; c,d=w
    return (a*c-b*d,a*d+b*c)

def witness():
    p=23
    # X=(2,3,6), Y=(-1,2,-2), Z=(1). B=(1,2,3,6) uses only squares.
    L=[(2,0),(3,0),(6,0),(0,-1),(0,2),(0,-2),(1,1)]
    sq={j*j%p for j in range(1,p)}
    assert p-1 not in sq and {1,2,3,6}<=sq
    z=[(0,0)]+[(1,1 if j in sq else -1) for j in range(1,p)]
    # ghat = z/64 so ||g||_infty <= 44/64
    total=0
    for s,t in product(range(p),repeat=2):
        if s==0 and t==0:continue
        term=(1,0);m=0
        for x,y in L:
            k=(s*x+t*y)%p
            if k:term=mul(term,z[k]);m+=1
        if m%2==0:
            assert term[1]==0
            total+=term[0]*64**(7-m)
    delta=F(total,64**7)
    assert delta==-F(8*22,64**6)
    return dict(p=p,L=L,delta=str(delta))

def proj(B,p):
    m=p-1
    while m%2==0:m//=2
    return tuple(pow(x,m,p) for x in B)

def run(p):
    units=list(range(1,p))
    counts=Counter()
    for X in cwr(units,3):
        B=[1,*X]
        if pair(B,p):continue
        for d in range(1,(p+1)//2):
            A=[1,p-1,d,p-d]
            C=[*X,1,d,p-d]
            def signed(row):
                v=Counter(proj(row,p))
                return tuple(v[i]-v[p-i] for i in range(1,(p+1)//2))
            assert signed(B)==signed(C) and not any(signed(A))
            if not any(signed(B)):counts['inconclusive']+=1;continue
            # Direct matrix for the antisymmetric real coordinates.
            H=set(proj(units,p))
            reps=sorted(i for i in H if i<p-i)
            mat=[]
            for s in reps:
                v=Counter(s*a%p for a in proj(B,p))
                mat.append([F(v[j]-v[p-j]) for j in reps]+[F(1)])
            theta=solve(mat)
            assert theta is not None
            for Arow,b in [(A,0),(B,1),(C,1)]:
                for s in reps:
                    v=Counter(s*a%p for a in proj(Arow,p))
                    assert sum(theta[j]*(v[x]-v[p-x]) for j,x in enumerate(reps))==b
            counts['negative']+=1
    return counts

if __name__=='__main__':
    print(json.dumps(dict(witness=witness(),fields={p:run(p) for p in (3,5,7,11,13,17)}),indent=2))

