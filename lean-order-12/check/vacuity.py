"""Check the Lean hypotheses (HypM, HypMn1, LemmaXHyp, TheoremUHyp, exact definitions of
MC/Affine.lean, MC/Assembly.lean, MC/Rank.lean) on PG(2,p), a = line at infinity, F = F_p.
n = p, so the arithmetic assumption m >= 2 of the theorems fails; the point is that the
hypotheses themselves are satisfiable (not contradictory)."""
import itertools, sys

def pg(q):
    pts=[]
    for v in itertools.product(range(q),repeat=3):
        if any(v):
            # normalise: first nonzero = 1
            i=next(k for k in range(3) if v[k]); inv=pow(v[i],q-2,q)
            w=tuple(x*inv%q for x in v)
            if w not in pts: pts.append(w)
    lines=pts[:]
    inc=lambda P,l: sum(a*b for a,b in zip(P,l))%q==0
    return pts,lines,inc

def rank(rows,p):
    rows=[r[:] for r in rows]; r=0
    if not rows: return 0
    ncol=len(rows[0])
    for c in range(ncol):
        piv=next((i for i in range(r,len(rows)) if rows[i][c]%p),None)
        if piv is None: continue
        rows[r],rows[piv]=rows[piv],rows[r]
        inv=pow(rows[r][c],p-2,p)
        rows[r]=[x*inv%p for x in rows[r]]
        for i in range(len(rows)):
            if i!=r and rows[i][c]%p:
                f=rows[i][c]; rows[i]=[(x-f*y)%p for x,y in zip(rows[i],rows[r])]
        r+=1
    return r

def nullspace(rows,ncol,p):
    # basis of {g : rows.g = 0}
    rows=[r[:] for r in rows]; r=0; pivs=[]
    for c in range(ncol):
        piv=next((i for i in range(r,len(rows)) if rows[i][c]%p),None)
        if piv is None: continue
        rows[r],rows[piv]=rows[piv],rows[r]
        inv=pow(rows[r][c],p-2,p); rows[r]=[x*inv%p for x in rows[r]]
        for i in range(len(rows)):
            if i!=r and rows[i][c]%p:
                f=rows[i][c]; rows[i]=[(x-f*y)%p for x,y in zip(rows[i],rows[r])]
        pivs.append(c); r+=1
    free=[c for c in range(ncol) if c not in pivs]; basis=[]
    for fc in free:
        v=[0]*ncol; v[fc]=1
        for i,pc in enumerate(pivs): v[pc]=(-rows[i][fc])%p
        basis.append(v)
    return basis

def main(p):
    pts,lines,inc=pg(p); a=0  # line index of a
    A=[i for i,P in enumerate(pts) if inc(P,lines[a])]
    aff=[i for i,P in enumerate(pts) if not inc(P,lines[a])]
    NL=len(lines)
    def InK(K,l): return l!=a and any(inc(pts[k],lines[l]) for k in K)
    def IsCls(i,l): return l!=a and inc(pts[i],lines[l])
    def rel(K):
        rows=[]
        for l in range(NL):
            if not InK(K,l):
                r=[0]*NL; r[l]=1; rows.append(r)
        for x in aff:
            rows.append([1 if inc(pts[x],lines[l]) else 0 for l in range(NL)])
        return nullspace(rows,NL,p)
    def netRank(K):
        rows=[[1 if (inc(pts[x],lines[l]) and InK(K,l)) else 0 for l in range(NL)] for x in aff]
        return rank(rows,p)
    def CCrows():
        rows=[]
        for i in A:
            cl=[l for l in range(NL) if IsCls(i,l)]
            for l in cl[1:]:
                r=[0]*NL; r[cl[0]]=1; r[l]=p-1; rows.append(r)
        return rows
    CC=CCrows()
    def inCC(g): return all(sum(x*y for x,y in zip(r,g))%p==0 for r in CC)
    n=p
    # rank + d = n|K|, and HypM
    okM=True; okn1=True
    for k in range(1,n+1):
        for K in itertools.combinations(A,k):
            d=len(rel(K)); r=netRank(K)
            assert r+d==n*k,(K,r,d)
            if k>=2:
                for i in K:
                    Ki=tuple(x for x in K if x!=i)
                    inc_=r-netRank(Ki)
                    if inc_< n-k+1: okM=False
                    if k==n-1 and inc_<2: okn1=False
    # LemmaX / TheoremU: for every 4 distinct classes (ordered = all orders equivalent, use combos)
    okU=True; cnt=0; dims=set()
    for K4 in itertools.combinations(A,4):
        t=[]
        for i in range(4):
            K3=[K4[j] for j in range(4) if j!=i]
            nc=[g for g in rel(K3) if not inCC(g)]
            assert nc, "3-subnet not special"
            t.append(nc[0])
        # dim of span(t) modulo CC: rank(CC rows? ) -> use rank of [CCbasis ; t] - rank(CCbasis)
        CCbasis=nullspace(CC,NL,p)  # functions constant on classes = nullspace of difference rows
        dimq=rank(CCbasis+t,p)-rank(CCbasis,p)
        dims.add((len(rel(K4)),dimq)); cnt+=1
        if dimq>2: okU=False
    print(f"PG(2,{p}): rank+d=n|K| ok; HypM={okM}; HypMn1={okn1}; 4-sets checked={cnt}; (d(K4), dim span t mod CC)={dims}; TheoremU/LemmaX hold={okU}")

for p in map(int,sys.argv[1:] or ['3','5']):
    main(p)
