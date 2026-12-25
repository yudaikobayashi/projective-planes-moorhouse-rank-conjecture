# Tables for TabHyp p (generalizes cert28/gen7.py). usage: python genp.py p
import itertools, sys
p=int(sys.argv[1]); n=4*p
def comps(t,k):
    if k==1: yield (t,); return
    for i in range(t+1):
        for r in comps(t-i,k-1): yield (i,)+r
def ac(h): return [sum(h[c]*h[(c+d)%p] for c in range(p)) for d in range(p)]
def key(h):
    A=ac(h); return tuple(A[d]-A[0] for d in range(1,(p-1)//2+1))
def shift(g,a): return tuple(g[(u+a)%p] for u in range(p))
def canon(g): return max(shift(g,a) for a in range(p))
def conv(a,b): return [sum(a[u]*b[(s-u)%p] for u in range(p)) for s in range(p)]
cands=[tuple(mu+p*x for x in F) for mu in range(4) for F in comps(4-mu,p)]
G={}
for h in cands:
    c=canon(h); L=G.setdefault(key(h),[])
    if c not in L: L.append(c)
print("cands",len(cands),"groups",len(G),"maxgroup",max(len(x) for x in G.values()),file=sys.stderr)
surv=[];tot=0
for K,L in G.items():
    for c in itertools.product(L,repeat=4):
        C={(i,j):conv(c[i],c[j]) for i in range(4) for j in range(4) if i<j}
        for E in range(p):
            tot+=1
            if all(C[(0,1)][s]==C[(2,3)][(-s-E)%p] and C[(0,2)][s]==C[(1,3)][(-s-E)%p] and C[(0,3)][s]==C[(1,2)][(-s-E)%p] for s in range(p)):
                surv.append((c,E))
print("tot",tot,"surv",len(surv),file=sys.stderr)
P0=tuple([n]+[0]*(p-1)); T0=tuple([p+3]+[3]*(p-1))
bad=[x for x in surv if all(g==P0 for g in x[0]) or all(g==T0 for g in x[0])]
surv=[x for x in surv if x not in bad]
MO={}
def mo(h,r,b):
    k=(h,r,b)
    if k not in MO:
        l=[(r*(c-b))%p for c in range(p)]
        MO[k]=(sum(h[c]*l[c] for c in range(p)),sum(h[c]*l[c]**2 for c in range(p)))
    return MO[k]
def mov(c,E,r,b):
    m=[mo(c[i],r,b[i]) for i in range(4)]
    f=sum(x[0] for x in m); q=sum(x[1] for x in m)
    v0=(-r*(sum(b)+E))%p
    v=v0+p*((f-n*v0)//(n*p))
    return n*q+2*sum(m[i][0]*m[j][0] for i in range(4) for j in range(i))-(2*v+p)*n*f+v*(v+p)*n*n
# greedy cover; search b only over a few offsets to keep it small
cover={}
left=set(range(len(surv))); chosen=[]
for idx,(c,E) in enumerate(surv):
    pass
def kills(idx,k):
    c,E=surv[idx]; return mov(c,E,k[0],k[1:])<0
import random
while left:
    idx=min(left)
    c,E=surv[idx]
    best=None
    for r in range(1,p):
        for b in itertools.product(range(p),repeat=4):
            k=(r,)+b
            if mov(c,E,r,b)<0:
                cnt=sum(1 for j in left if kills(j,k))
                if best is None or cnt>best[0]: best=(cnt,k)
            if best and best[0]>len(left)//2: break
        if best and best[0]>len(left)//2: break
    if best is None: print("NOT KILLED",c,E,file=sys.stderr); left.discard(idx); continue
    chosen.append(best[1]); left={j for j in left if not kills(j,best[1])}
print("certs",len(chosen),file=sys.stderr)
fmt=lambda t:"["+", ".join(map(str,t))+"]"
out="def groups : List (List ℤ × List (List ℕ)) :=\n  ["+",\n   ".join("(%s, [%s])"%(fmt(K),", ".join(map(fmt,L))) for K,L in G.items())+"]\n\ndef certs : List (List ℕ) :=\n  ["+",\n   ".join(fmt(k) for k in chosen)+"]\n"
open("tab%d.txt"%p,"w",encoding="utf8").write(out)
