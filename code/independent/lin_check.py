# For each linear-type orbit rep: T (all four nonzero) is a projective line Lambda, and delta -> [delta^(i)] maps T onto S_i bijectively.
import json, itertools, sys
from math import comb
for p in (3,5,7):
    def norm(v):
        for a in v:
            if a%p:
                inv=pow(a,p-2,p); return tuple((x*inv)%p for x in v)
    P3=sorted(set(norm(v) for v in itertools.product(range(p),repeat=4) if any(v)))
    for sol in json.load(open(f"supp_orbits_{p}.json")):
        S=[set(map(tuple,s)) for s in sol]
        if any(len(s)!=p+1 for s in S): continue
        T=[d for d in P3 if all(norm(tuple(d[j] for j in range(4) if j!=i)) in S[i] for i in range(4))]
        # projective line test: span of T has dim 2 -> all T in span of first two
        a,b=T[0],T[1]
        span=set(norm(tuple((x*u+y*w)%p for u,w in zip(a,b))) for x in range(p) for y in range(p) if x or y)
        onto=all(set(norm(tuple(d[j] for j in range(4) if j!=i)) for d in T)==S[i] for i in range(4))
        print(p,"|T|=",len(T),"T is the line through T0,T1:",set(T)==span,"onto S_i:",onto)
print("counts:",comb(21,6),comb(18,3),2*comb(21,6)/comb(18,3),"| n=12:",comb(13,5),comb(10,2),2*comb(13,5)/comb(10,2),"| n=28:",comb(29,6),comb(26,3),2*comb(29,6)/comb(26,3))
