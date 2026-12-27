"""Small exact LP verifier. No external packages; enumeration is for small examples."""
from fractions import Fraction as F
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb

def determinant(a,b):
    return a[0]*b[1]-a[1]*b[0]

def tables(cols):
    assert all(a or b for a,b in cols)
    groups=defaultdict(list)
    for a,b in cols: groups[(F(b,a) if a else None)].append((a,b))
    assert len(groups)>=2
    return [(len(g), [d for v in cols if (d:=determinant(g[0],v))]) for g in groups.values()]

def solve(system):
    mat=[list(map(F,row)) for row in system]
    for j in range(len(mat)):
        i=next((i for i in range(j,len(mat)) if mat[i][j]),None)
        if i is None:return
        mat[j],mat[i]=mat[i],mat[j]
        pivot=mat[j][j]
        mat[j]=[x/pivot for x in mat[j]]
        for i in range(len(mat)):
            if i!=j:mat[i]=[x-mat[i][j]*y for x,y in zip(mat[i],mat[j])]
    return [row[-1] for row in mat]

def test_lp(target,sources):
    t=Counter(map(abs,target))
    bound=[2*x for x in t.values()]+[2*len(target)-2]
    cols={}
    for j,B in sources:
        for a in t:
            scale=F(a,abs(B[0]))
            b=Counter(abs(v)*scale for v in B)
            if b.keys()<=t.keys():cols[tuple(b[v] for v in t)+(len(B),)]=(j,scale)
    # A vertex supported on s columns has s-1 independent tight inequalities
    # in addition to the normalization.
    for s in range(1,min(len(cols),len(bound)+1)+1):
        for sub in combinations(cols,s):
            rows=[list(r)+[v] for r,v in zip(zip(*sub),bound)]
            for active in combinations(rows,s-1):
                z=solve([[1]*(s+1),*active])
                if z and min(z)>=0 and all(sum(x*y for x,y in zip(z,r))<=r[-1] for r in rows):
                    return [(cols[c],x) for c,x in zip(sub,z) if x]
    return None

def classify(cols):
    T=tables(cols)
    sources=[(j,B) for j,(r,B) in enumerate(T) if r%2]
    assert all(Counter(B)==Counter(-x for x in B) for j,B in sources)
    return [test_lp(B,sources) for r,B in T if r%2==0]

def pairs(a,b):return [(a,b),(-a,-b)]
yes=pairs(1,0)+pairs(1,1)+pairs(1,2)+[(0,1)]
no=pairs(1,0)+pairs(2,14)+pairs(3,51)+[(0,5)]
degree=pairs(1,0)*2+pairs(1,1)+[(0,1)]
# Three odd directions: a zero-sum triple of singleton columns and
# two pairs in one other direction. Even class of size 4.
multi=[(1,0),(0,1),(-1,-1)]+pairs(1,-1)*2
def E(b,m):return ((1+m)**b+(1-m)**b)/2
def D(b,m):return ((1+m)**b-(1-m)**b)/2

def direct(cols,p,den,g):
    # brute force solve pivot variables. Compare (1) using integer convolutions
    # for each of the short one-equation tables, without complex arithmetic.
    i,j=next((i,j) for i,j in combinations(range(len(cols)),2) if determinant(cols[i],cols[j])%p)
    others=[v for l,v in enumerate(cols) if l not in (i,j)]
    inv=pow(determinant(cols[i],cols[j]),-1,p)
    S=0
    for xs in product(range(p),repeat=len(others)):
        b=tuple(-sum(v[h]*x for v,x in zip(others,xs)) for h in (0,1))
        vals=xs+(determinant(b,cols[j])*inv%p,determinant(cols[i],b)*inv%p)
        a=c=1
        for x in vals:a*=den+g[x];c*=den-g[x]
        S+=a+c
    m=F(sum(g),den*p)
    k=len(cols)
    delta=E(k,m)-1
    for r,B in tables(cols):
        assert all(x%p for x in B)
        hist=[1]+[0]*(p-1)
        for b in B:
            hist=[sum(hist[(v-b*x)%p]*g[x] for x in range(p)) for v in range(p)]
        T=F(hist[0],p**(len(B)-1)*den**len(B))-m**len(B)
        delta+=T*(E(r,m) if r%2 else D(r,m))
    assert delta==F(S,2*p**(k-2)*den**k)-1
    return delta

if __name__=='__main__':
    for name,cols,want in [('yes',yes,True),('ratio',no,False),('degree',degree,False),('multi',multi,False)]:
        z=classify(cols)
        print(name,z)
        assert all(z)==want
    for name,cols in [('yes',yes),('degree',degree),('multi',multi)]:
        print(name,'direct expansion',direct(cols,5,7,[-5,-1,2,5,7]))
    # p=5, n=8. g=m-t*sum_{j=1}^8(chi_j+conjugate chi_j)
    # Every nonzero coefficient in every short equation for 'degree' is +/-1.
    t=F(1,20); m=F(3,2)*t**3
    assert m+16*t<1
    assert sorted((r,len(B),set(map(abs,B))=={1}) for r,B in tables(degree))==[(1,6,True),(2,5,True),(4,3,True)]
    delta=E(7,m)-1+16*(t**6-D(2,m)*t**5-D(4,m)*t**3)
    print('degree explicit delta',delta,float(delta))
    assert delta<0
    # Finite stress test of the scalar estimate, not the universal proof.
    cases=0
    for k in range(5,36,2):
        for num in range(21):
            m=F(num,20)
            for r in range(2,k,2):
                c=max(1,2*r-k)
                assert D(r,m)**2*(k-c)**2<=4*r*r*(E(k,m)-1)*E(c,m)
                cases+=1
    print('scalar checks',cases)

