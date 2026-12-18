# Necessary condition for structure (*) (notes/lemma_x.md, Prop. 3.3): g_1..g_4 : F_p -> Z>=0, sum m, not concentrated at one point; sum psi_i = 0.
# Is there a nonnegative real q(c1,c2,c3) (c4 = -c1-c2-c3) whose six 2-dimensional marginals are p^2 g_i(x) g_j(y)? (LP)  Usage: python qlp.py p m
import sys, itertools, numpy as np
from scipy.optimize import linprog
p=int(sys.argv[1]); m=int(sys.argv[2])
def comps(total,parts):
    if parts==1: yield (total,); return
    for k in range(total+1):
        for r in comps(total-k,parts-1): yield (k,)+r
G=[g for g in comps(m,p) if max(g)<m]
def conv(g,h):
    r=[0]*p
    for i in range(p):
        if g[i]:
            for j in range(p): r[(i+j)%p]+=g[i]*h[j]
    return tuple(r)
refl=lambda r: tuple(r[(-i)%p] for i in range(p))
cv={}
for g in G:
    for h in G: cv.setdefault(conv(g,h),[]).append((g,h))
quads=[]
for g1 in G:
    if g1[0]==0: continue  # shift normalisation is not free for all four; keep simple: no normalisation except below
    for g2 in G:
        for (g3,g4) in cv.get(refl(conv(g1,g2)),[]):
            if conv(g1,g3)==refl(conv(g2,g4)) and conv(g1,g4)==refl(conv(g2,g3)):
                quads.append((g1,g2,g3,g4))
print("p",p,"m",m,"g count",len(G),"quadruples passing convolution test (g1[0]>0):",len(quads),flush=True)
idx={c:i for i,c in enumerate(itertools.product(range(p),repeat=3))}
def feasible(gs):
    rows=[];rhs=[]
    cells=[c+((-sum(c))%p,) for c in idx]
    for i,j in itertools.combinations(range(4),2):
        for u in range(p):
            for v in range(p):
                r=np.zeros(len(cells))
                for k,c in enumerate(cells):
                    if c[i]==u and c[j]==v: r[k]=1
                rows.append(r); rhs.append(gs[i][u]*gs[j][v])
    res=linprog(np.zeros(len(cells)),A_eq=np.array(rows),b_eq=np.array(rhs),bounds=(0,None),method="highs")
    return res.status==0
seen={}
nf=0
for q in quads:
    # identify quadruples that differ by a permutation of the four classes (coarse)
    key=tuple(sorted(q))
    if key in seen: continue
    f=feasible(q); seen[key]=f; nf+=f
    if f: print("feasible",q,flush=True)
print("classes (up to permutation of the four)",len(seen),"feasible",nf)
