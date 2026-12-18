# Search for a 4-net of order 20 with structure (*) (p=5, m=4, g_i = J - x^0); notes/lemma_x.md, Prop. 3.4-3.5.
# X_i = F_5 x F_5^* (coordinates (a_i, psi_i)). Point = (a1,c1,a2,c2). Unknown F = psi_3.
# a3 = -a1-a2, psi4 = -c1-c2-F, a4 = -(k1 a1 + k2 a2 + l1 c1 + l2 c2).
# Usage: python star20.py k1 k2 l1 l2 [timelimit_sec]   (or no arguments: all 192 tuples with k1 != k2)
# Results are appended to star20_results.txt (resumable: finished tuples are skipped).
# Constraint families (necessary conditions only): R, C = class 3 vs classes 1, 2; R', C' = class 4 vs classes 1, 2; O = classes 3 vs 4.
import sys, itertools, os, time
from ortools.sat.python import cp_model
if len(sys.argv)==1:
    import subprocess
    for k in itertools.product(range(1,5),repeat=4):
        if k[0]!=k[1]: subprocess.run([sys.executable,__file__]+[str(x) for x in k])
    sys.exit()
p=5; S=[1,2,3,4]
k1,k2,l1,l2=[int(t) for t in sys.argv[1:5]]; tl=float(sys.argv[5]) if len(sys.argv)>5 else 600
tag="%d %d %d %d"%(k1,k2,l1,l2)
RES="star20_results.txt"
if os.path.exists(RES) and any(line.startswith(tag+" |") and "UNKNOWN" not in line for line in open(RES)):
    print("done already",tag); sys.exit()
inv=lambda x: pow(x%p,p-2,p)
mdl=cp_model.CpModel()
cells=[(a1,c1,a2,c2) for a1 in range(p) for c1 in S for a2 in range(p) for c2 in S]
b={}
for ce in cells:
    a1,c1,a2,c2=ce
    for v in S:
        if (c1+c2+v)%p!=0: b[ce,v]=mdl.NewBoolVar("")
    mdl.AddExactlyOne([b[ce,v] for v in S if (ce,v) in b])
def alldiff(group, key):  # key(ce,v) -> label; at most one per label
    d={}
    for ce in group:
        for v in S:
            if (ce,v) in b: d.setdefault(key(ce,v),[]).append(b[ce,v])
    for lab,lits in d.items():
        if len(lits)>1: mdl.AddAtMostOne(lits)
F=lambda ce,v: v
P4=lambda ce,v: (-ce[1]-ce[3]-v)%p
for a1 in range(p):
    for a2 in range(p):
        for c in S:
            alldiff([(a1,c,a2,c2) for c2 in S],F)   # R
            alldiff([(a1,c1,a2,c) for c1 in S],F)   # C
for a in range(p):
    for c in S:
        for d in range(p):
            alldiff([(a,c,(-d-k1*a-l1*c-l2*c2)*inv(k2)%p,c2) for c2 in S],P4)   # R'
            alldiff([((-d-k2*a-l2*c-l1*c1)*inv(k1)%p,c1,a,c) for c1 in S],P4)   # C'
for s in range(p):
    for d in range(p):
        for sg in range(p):
            g=[]
            for c1 in S:
                c2=(sg-c1)%p
                if c2==0: continue
                a1=(-d-k2*s-l1*c1-l2*c2)*inv(k1-k2)%p
                g.append((a1,c1,(s-a1)%p,c2))
            alldiff(g,F)   # O
sol=cp_model.CpSolver(); sol.parameters.num_workers=2; sol.parameters.max_time_in_seconds=tl
t=time.time(); st=sol.Solve(mdl); name=sol.StatusName(st)
out=tag+" | "+{"INFEASIBLE":"contradiction","OPTIMAL":"FOUND","FEASIBLE":"FOUND"}.get(name,"UNKNOWN")+" | %.1fs"%(time.time()-t)
if name in("OPTIMAL","FEASIBLE"):
    out+=" | "+"".join(str(next(v for v in S if (ce,v) in b and sol.Value(b[ce,v]))) for ce in cells)
open(RES,"a").write(out+"\n"); print(out[:200])
