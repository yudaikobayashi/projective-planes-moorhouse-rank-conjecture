# Independent case (t_1..t_4 independent mod constants): support patterns S_i in P^2(F_p)
# allowed by rule (R) on P^3(F_p) and the blocking condition (every 2-dim subspace of the
# coefficient space F_p^3 of class i carries a nonzero Phi_i off the origin, since p^2 does not divide n).
import sys, itertools
from ortools.sat.python import cp_model
p=int(sys.argv[1]); LIMIT=int(sys.argv[2]) if len(sys.argv)>2 else 100000
def norm(v):
    for x in v:
        if x%p:
            iv=pow(x,p-2,p); return tuple(y*iv%p for y in v)
    return None
P2=sorted({norm(v) for v in itertools.product(range(p),repeat=3) if any(v)})
P3=sorted({norm(v) for v in itertools.product(range(p),repeat=4) if any(v)})
coord=lambda v: sum(1 for x in v if x)==1
mdl=cp_model.CpModel()
S=[{v:mdl.NewBoolVar(f"S{i}_{v}") for v in P2 if not coord(v)} for i in range(4)]
def lits(d):
    L=[]
    for i in range(4):
        v=norm(tuple(d[j] for j in range(4) if j!=i))
        if v is None: return None
        if coord(v): continue
        L.append(S[i][v])
    return L
for d in P3:
    L=lits(d)
    if L is None or len(L)<2: continue
    s=sum(L)
    if len(L)==4:
        mdl.AddAllowedAssignments(L,[t for t in itertools.product((0,1),repeat=4) if sum(t) in (0,1,4)])
    else:
        mdl.Add(s<=1)
# blocking
for l in P2:
    pts=[v for v in P2 if sum(a*b for a,b in zip(l,v))%p==0 and not coord(v)]
    for i in range(4): mdl.Add(sum(S[i][v] for v in pts)>=1)
# torus normalization: A_3^{12} contains 1, A_2^{13} contains 1, A_2^{14} contains 1
# class 3 (index 2) coords (d1,d2,d4): point (1,1,0); class 2 (index 1) coords (d1,d3,d4): (1,1,0) and (1,0,1)
mdl.Add(S[2][(1,1,0)]==1); mdl.Add(S[1][(1,1,0)]==1); mdl.Add(S[1][(1,0,1)]==1)
OUT=open(f"supp4_{p}.txt","w")
class CB(cp_model.CpSolverSolutionCallback):
    def __init__(s): super().__init__(); s.n=0; s.stats={}
    def on_solution_callback(s):
        s.n+=1
        Sv=[frozenset(v for v in S[i] if s.Value(S[i][v])) for i in range(4)]
        T=0
        for d in P3:
            if all(x for x in d):
                if all(norm(tuple(d[j] for j in range(4) if j!=i)) in Sv[i] for i in range(4)): T+=1
        key=(tuple(len(x) for x in Sv),T)
        s.stats[key]=s.stats.get(key,0)+1
        OUT.write(repr([sorted(x) for x in Sv])+"\n"); OUT.flush()
        if s.n>=LIMIT: s.StopSearch()
slv=cp_model.CpSolver(); slv.parameters.num_workers=1; slv.parameters.enumerate_all_solutions=True
cb=CB(); st=slv.Solve(mdl,cb)
print("p",p,"status",slv.StatusName(st),"solutions",cb.n)
for k in sorted(cb.stats): print(k,cb.stats[k])
