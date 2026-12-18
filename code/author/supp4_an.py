# analyse supp4_{p}.txt: independent re-check of rule (R)+blocking, sizes of A_i^{jk}, whether S_i is a line
import sys, itertools
p=int(sys.argv[1])
def norm(v):
    for x in v:
        if x%p:
            iv=pow(x,p-2,p); return tuple(y*iv%p for y in v)
P2=sorted({norm(v) for v in itertools.product(range(p),repeat=3) if any(v)})
for line in open(f"supp4_{p}.txt"):
    S=[set(map(tuple,x)) for x in eval(line)]
    # re-check (R) by direct loop over all nonzero delta
    ok=True
    for d in itertools.product(range(p),repeat=4):
        if not any(d): continue
        cnt=0
        for i in range(4):
            v=tuple(d[j] for j in range(4) if j!=i)
            if not any(v): cnt+=1; continue
            if norm(v) in S[i]: cnt+=1
        if cnt not in (0,1,4): ok=False
    for i in range(4):
        for l in P2:
            if not any(sum(a*b for a,b in zip(l,v))%p==0 for v in S[i]): ok=False
        if any(sum(1 for x in v if x)==1 for v in S[i]): ok=False
    ks=[[sum(1 for v in S[i] if v[z]==0) for z in range(3)] for i in range(4)]
    isline=[any(all(sum(a*b for a,b in zip(l,v))%p==0 for v in S[i]) for l in P2) for i in range(4)]
    print("ok",ok,"sizes",[len(x) for x in S],"k on coord lines",ks,"line",isline)
