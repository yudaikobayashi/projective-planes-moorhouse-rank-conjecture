"""Independent re-enumeration of the support patterns of the independent type for p = 3
(theorem_u.md Prop. 6.2, rules (F1), (F2), (R)), written from the statement only."""
import itertools
p=3
def norm(v):
    v=tuple(x%p for x in v)
    if not any(v): return None
    i=next(k for k in range(len(v)) if v[k]); inv=pow(v[i],p-2,p)
    return tuple(x*inv%p for x in v)
P2=sorted({norm(v) for v in itertools.product(range(p),repeat=3) if any(v)})
idx={v:i for i,v in enumerate(P2)}
lines=[[i for i,v in enumerate(P2) if sum(a*b for a,b in zip(v,l))%p==0] for l in P2]
coord=[idx[norm(e)] for e in [(1,0,0),(0,1,0),(0,0,1)]]
allowed=[i for i in range(len(P2)) if i not in coord]
blk=[]
for r in range(1,len(allowed)+1):
    for S in itertools.combinations(allowed,r):
        m=0
        for i in S: m|=1<<i
        if all(any(m>>j&1 for j in L) for L in lines): blk.append(m)
P3=sorted({norm(v) for v in itertools.product(range(p),repeat=4) if any(v)})
# for each delta and class i: None (delta^(i)=0, counts) or point index
info=[[ (None if norm(d[:i]+d[i+1:]) is None else idx[norm(d[:i]+d[i+1:])]) for i in range(4)] for d in P3]
def cnt(d,S,r):
    c=0
    for i in range(r):
        q=info[d][i]
        if q is None or (S[i]>>q&1): c+=1
    return c
def ok(S):
    r=len(S); rem=4-r
    for d in range(len(P3)):
        c=cnt(d,S,r)
        if not any(c+x in (0,1,4) for x in range(rem+1)): return False
    return True
sols=[]
def rec(S):
    if len(S)==4: sols.append(tuple(S)); return
    for m in blk:
        S2=S+[m]
        if ok(S2): rec(S2)
rec([])
islines=lambda m: any(m==sum(1<<j for j in L) for L in lines)
print("blocking sets:",len(blk),"solutions:",len(sols),"all S_i lines:",all(all(islines(m) for m in s) for s in sols))
