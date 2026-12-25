"""Largest number of special triples on t points: links have no induced diamond, no c+3 points with all triples special.
Exhaustive (no solver): extension point by point up to isomorphism for t <= 6; t = 7 by CP-SAT and by a bound from t = 6."""
import itertools,sys
from ortools.sat.python import cp_model
def model(t,c):
    T=list(itertools.combinations(range(t),3)); m=cp_model.CpModel(); s={x:m.NewBoolVar('') for x in T}; g=lambda *a:s[tuple(sorted(a))]
    for u in range(t):
        for y,w in itertools.combinations([v for v in range(t) if v!=u],2):
            for x,z in itertools.combinations([v for v in range(t) if v not in(u,y,w)],2):
                m.AddBoolOr([g(u,y,w).Not(),g(u,y,x).Not(),g(u,y,z).Not(),g(u,w,x).Not(),g(u,w,z).Not(),g(u,x,z)])
    for K in itertools.combinations(range(t),c+3): m.AddBoolOr([s[x].Not() for x in itertools.combinations(K,3)])
    m.Maximize(sum(s.values())); S=cp_model.CpSolver(); S.parameters.num_workers=8; S.parameters.max_time_in_seconds=400
    st=S.Solve(m); return S.StatusName(st),int(S.ObjectiveValue()),S.BestObjectiveBound()
def brute(t,c):
    T=list(itertools.combinations(range(t),3)); ix={x:i for i,x in enumerate(T)}; b=lambda *a:1<<ix[tuple(sorted(a))]; bad=[]
    for u in range(t):
        for y,w in itertools.combinations([v for v in range(t) if v!=u],2):
            for x,z in itertools.combinations([v for v in range(t) if v not in(u,y,w)],2):
                bad.append((b(u,y,w)|b(u,y,x)|b(u,y,z)|b(u,w,x)|b(u,w,z),b(u,x,z)))
    comp=[sum(b(*x) for x in itertools.combinations(K,3)) for K in itertools.combinations(range(t),c+3)]
    return max(bin(S).count('1') for S in range(1<<len(T)) if all(S&a!=a or S&d for a,d in bad) and all(S&k!=k for k in comp))
for c in (2,3):
    print('c',c,'exhaustive:',{t:brute(t,c) for t in (5,6)},'solver:',{t:model(t,c) for t in (5,6,7)},flush=True)
