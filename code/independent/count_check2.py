# Second independent check of Theorem 10.3 (notes/counts.md), written without reading
# count_check.py or the author's count_bound.py. Exact rational arithmetic.
from fractions import Fraction as F
from math import comb
import itertools
# x(k): for a 4-set with k non-special triples, the number of splits {u,v}|{j,j'} with
# {u,v,j}, {u,v,j'} special and {u,j,j'} or {v,j,j'} non-special; compared with 3k - k(k-1)
pts=range(4); trip=list(itertools.combinations(pts,3))
for k in range(5):
    vals=set()
    for NS in itertools.combinations(trip,k):
        x=0
        for uv in itertools.combinations(pts,2):
            jj=tuple(p for p in pts if p not in uv)
            t1=tuple(sorted(uv+(jj[0],)));t2=tuple(sorted(uv+(jj[1],)))
            o1=tuple(sorted(jj+(uv[0],)));o2=tuple(sorted(jj+(uv[1],)))
            if t1 not in NS and t2 not in NS and (o1 in NS or o2 in NS): x+=1
        vals.add(x)
    print("k",k,"x",vals,"bound",3*k-k*(k-1))
for n,c in [(12,2),(20,3),(28,3)]:
    N=n+1;T=comb(N,3);P=comb(N,2)
    h=lambda d:d*(d-c)/F(2)+(N-2-d)*(N-3-d)
    feas=[s for s in range(T+1) if P*h(F(3*s,P))<=3*(T-s)*(N-3)]
    smax=max(feas); assert feas==list(range(smax+1))
    print("n",n,"smax",smax,"mu>=",T-smax,"T",T,"ratio",float(F(T-smax,T)))
    g=lambda d:d*(d-c)/F(2)
    s0=max(s for s in range(T+1) if P*g(F(3*s,P))<=3*(T-s)*(N-3))
    print("  first form mu>=",T-s0)
