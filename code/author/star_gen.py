# Generalisation of star20.py for controls: choose p, the value set S of psi, and which constraint families to use.
# python star_gen.py p S (e.g. 1234 / 01234) fams (e.g. RCrcO) k1 k2 l1 l2 [tl] [any 9th argument: check a found solution is a 4-net]
import sys, time
from ortools.sat.python import cp_model
p=int(sys.argv[1]); S=[int(ch) for ch in sys.argv[2]]; fams=sys.argv[3]
k1,k2,l1,l2=[int(t) for t in sys.argv[4:8]]; tl=float(sys.argv[8]) if len(sys.argv)>8 else 60
inv=lambda x: pow(x%p,p-2,p)
mdl=cp_model.CpModel()
cells=[(a1,c1,a2,c2) for a1 in range(p) for c1 in S for a2 in range(p) for c2 in S]
b={}
for ce in cells:
    a1,c1,a2,c2=ce
    for v in S:
        if (-c1-c2-v)%p in S: b[ce,v]=mdl.NewBoolVar("")
    mdl.AddExactlyOne([b[ce,v] for v in S if (ce,v) in b])
def alldiff(group,key):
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
            if 'R' in fams: alldiff([(a1,c,a2,c2) for c2 in S],F)
            if 'C' in fams: alldiff([(a1,c1,a2,c) for c1 in S],F)
for a in range(p):
    for c in S:
        for d in range(p):
            if 'r' in fams: alldiff([(a,c,(-d-k1*a-l1*c-l2*c2)*inv(k2)%p,c2) for c2 in S],P4)
            if 'c' in fams: alldiff([((-d-k2*a-l2*c-l1*c1)*inv(k1)%p,c1,a,c) for c1 in S],P4)
if 'O' in fams:
  for s in range(p):
    for d in range(p):
        for sg in range(p):
            g=[]
            for c1 in S:
                c2=(sg-c1)%p
                if c2 not in S: continue
                a1=(-d-k2*s-l1*c1-l2*c2)*inv(k1-k2)%p
                g.append((a1,c1,(s-a1)%p,c2))
            alldiff(g,F)
sol=cp_model.CpSolver(); sol.parameters.num_workers=2; sol.parameters.max_time_in_seconds=tl
t=time.time(); st=sol.Solve(mdl)
print(p,S,fams,k1,k2,l1,l2,sol.StatusName(st),"%.1fs"%(time.time()-t))
if sol.StatusName(st) in("OPTIMAL","FEASIBLE") and len(sys.argv)>9:
    # independent check: do the four classes form a 4-net?
    val={ce:next(v for v in S if (ce,v) in b and sol.Value(b[ce,v])) for ce in cells}
    def cls(ce):
        a1,c1,a2,c2=ce; f=val[ce]
        return ((a1,c1),(a2,c2),((-a1-a2)%p,f),((-(k1*a1+k2*a2+l1*c1+l2*c2))%p,(-c1-c2-f)%p))
    ok=all(len({(cls(ce)[i],cls(ce)[j]) for ce in cells})==len(cells) for i in range(4) for j in range(i+1,4))
    print("net check",ok)
