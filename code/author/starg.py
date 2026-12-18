# Search for a 4-net of order n = p*m with structure (*) for a general multiplicity g (an encoding different from star20.py).
# X_i = {(a, c, e) : a in F_p, c in F_p, 0 <= e < g[c]} (the same g for all four classes, normalised so that sum psi_i = 0).
# Point = (x1, x2) in X_1 x X_2. a3 = -a1-a2, a4 = -(k1 a1 + k2 a2 + l1 c1 + l2 c2), c4 = -c1-c2-c3.
# Unknown: the state (c3, e3, e4) of each point. Condition: for each of the 6 pairs of classes, point -> (label i, label j) is injective.
# Usage: python starg.py p g (e.g. 5 01111) [timelimit]. Runs all (k1,k2,l1,l2) in (F_p^*)^4 and appends to starg_<p>_<g>.txt (finished tuples are skipped).
import sys, itertools, os, time
from ortools.sat.python import cp_model
p=int(sys.argv[1]); g=[int(ch) for ch in sys.argv[2]]; tl=float(sys.argv[3]) if len(sys.argv)>3 else 300
budget=float(sys.argv[4]) if len(sys.argv)>4 else 1e9
m=sum(g); n=p*m
X=[(a,c,e) for a in range(p) for c in range(p) for e in range(g[c])]
RES="starg_%d_%s.txt"%(p,sys.argv[2])
done=set()
if os.path.exists(RES):
    done={l.split(" |")[0] for l in open(RES) if "UNKNOWN" not in l}
def run(k1,k2,l1,l2):
    mdl=cp_model.CpModel()
    occ={}   # (pair, label_i, label_j) -> literals
    allv=[]
    for x1 in X:
        for x2 in X:
            a1,c1,_=x1; a2,c2,_=x2
            a3=(-a1-a2)%p; a4=(-(k1*a1+k2*a2+l1*c1+l2*c2))%p
            lits=[]
            for c3 in range(p):
                c4=(-c1-c2-c3)%p
                for e3 in range(g[c3]):
                    for e4 in range(g[c4]):
                        v=mdl.NewBoolVar(""); lits.append(v)
                        x3=(a3,c3,e3); x4=(a4,c4,e4)
                        for key in (("13",x1,x3),("23",x2,x3),("14",x1,x4),("24",x2,x4),("34",x3,x4)):
                            occ.setdefault(key,[]).append(v)
            if not lits: return "contradiction(no state)"
            mdl.AddExactlyOne(lits); allv.append(lits)
    for key,lits in occ.items():
        if len(lits)>1: mdl.AddAtMostOne(lits)
    s=cp_model.CpSolver(); s.parameters.num_workers=2; s.parameters.max_time_in_seconds=tl
    st=s.StatusName(s.Solve(mdl))
    return {"INFEASIBLE":"contradiction","OPTIMAL":"FOUND","FEASIBLE":"FOUND"}.get(st,"UNKNOWN")
t0=time.time()
for k1,k2,l1,l2 in itertools.product(range(1,p),repeat=4):
    tag="%d %d %d %d"%(k1,k2,l1,l2)
    if tag in done: continue
    if time.time()-t0>budget: print("budget reached; rerun to resume"); break
    t=time.time(); r=run(k1,k2,l1,l2)
    open(RES,"a").write("%s | %s | %.1fs\n"%(tag,r,time.time()-t))
from collections import Counter
print(RES,Counter(l.split(" | ")[1] for l in open(RES)))
