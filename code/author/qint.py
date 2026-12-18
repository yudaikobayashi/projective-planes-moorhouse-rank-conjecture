# Exact version of qlp.py (integer q, CP-SAT). Usage: python qint.py p m
import sys, itertools
from ortools.sat.python import cp_model
p=int(sys.argv[1]); m=int(sys.argv[2])
def comps(total,parts):
    if parts==1: yield (total,); return
    for k in range(total+1):
        for r in comps(total-k,parts-1): yield (k,)+r
G=[g for g in comps(m,p) if max(g)<m]
def conv(g,h):
    r=[0]*p
    for i in range(p):
        for j in range(p): r[(i+j)%p]+=g[i]*h[j]
    return tuple(r)
refl=lambda r: tuple(r[(-i)%p] for i in range(p))
cells=[c+((-sum(c))%p,) for c in itertools.product(range(p),repeat=3)]
def feasible(gs):
    mdl=cp_model.CpModel(); q=[mdl.NewIntVar(0,p*p*m*m,"") for _ in cells]
    for i,j in itertools.combinations(range(4),2):
        for u in range(p):
            for v in range(p):
                mdl.Add(sum(q[k] for k,c in enumerate(cells) if c[i]==u and c[j]==v)==p*p*gs[i][u]*gs[j][v])
    s=cp_model.CpSolver(); s.parameters.num_workers=1; s.parameters.max_time_in_seconds=60
    return s.StatusName(s.Solve(mdl))
seen={}
# Normalisation g1[0] > 0 and permutations of the four classes; the convolution filter (consistency of psi_1+psi_2 = -(psi_3+psi_4)) is kept for speed.
cv={}
for g in G:
    for h in G: cv.setdefault(conv(g,h),[]).append((g,h))
for g1 in G:
    if g1[0]==0: continue
    for g2 in G:
        for (g3,g4) in cv.get(refl(conv(g1,g2)),[]):
            key=tuple(sorted((g1,g2,g3,g4)))
            if key in seen: continue
            seen[key]=feasible((g1,g2,g3,g4))
from collections import Counter
print("p",p,"m",m,Counter(seen.values()))
for k,v in seen.items():
    if v!="INFEASIBLE": print(v,k)
