"""Minimum number of non-special triples on N points under
 (D) every link G_u is diamond-free (Corollary 1), (M) no 6 points a,b;c.. with all 16 triples meeting {a,b} special (Cor 6.6)
For N=8 the bounds for 6 and 7 points are added as cuts, and "special >= 32" is tested."""
import itertools
from ortools.sat.python import cp_model
def solve(N,D=True,M=True,tl=300):
    m=cp_model.CpModel(); x={frozenset(t):m.NewBoolVar('') for t in itertools.combinations(range(N),3)}
    s=lambda *t:x[frozenset(t)]
    if D:
        for u in range(N):
            R=[v for v in range(N) if v!=u]
            for y,w in itertools.combinations(R,2):
                for a,b in itertools.combinations([v for v in R if v not in(y,w)],2):
                    m.AddBoolOr([s(u,y,w).Not(),s(u,y,a).Not(),s(u,y,b).Not(),s(u,w,a).Not(),s(u,w,b).Not(),s(u,a,b)])
    if M:
        for S in itertools.combinations(range(N),6):
            for a,b in itertools.combinations(S,2):
                m.AddBoolOr([s(*t).Not() for t in itertools.combinations(S,3) if a in t or b in t])
    m.Minimize(sum(1-v for v in x.values()))
    sv=cp_model.CpSolver(); sv.parameters.max_time_in_seconds=tl; sv.parameters.num_workers=8
    st=sv.Solve(m); ns=[tuple(sorted(t)) for t,v in x.items() if not sv.Value(v)]
    return sv.StatusName(st),int(sv.ObjectiveValue()),sv.BestObjectiveBound(),sorted(ns)
for N in (6,7):
    st,v,b,ns=solve(N); print(N,'points: minimum number of non-special triples',st,v,'attained by',ns,flush=True)
print('1330*14/35 =',1330*14/35)
N=8;m=cp_model.CpModel(); x={frozenset(t):m.NewBoolVar('') for t in itertools.combinations(range(N),3)}
s=lambda *t:x[frozenset(t)]
for u in range(N):
    R=[v for v in range(N) if v!=u]
    for y,w in itertools.combinations(R,2):
        for a,b in itertools.combinations([v for v in R if v not in(y,w)],2):
            m.AddBoolOr([s(u,y,w).Not(),s(u,y,a).Not(),s(u,y,b).Not(),s(u,w,a).Not(),s(u,w,b).Not(),s(u,a,b)])
for S in itertools.combinations(range(N),6):
    for a,b in itertools.combinations(S,2): m.AddBoolOr([s(*t).Not() for t in itertools.combinations(S,3) if a in t or b in t])
    m.Add(sum(x[frozenset(t)] for t in itertools.combinations(S,3))<=14)
for S in itertools.combinations(range(N),7): m.Add(sum(x[frozenset(t)] for t in itertools.combinations(S,3))<=21)
d=[sum(v for t,v in x.items() if u in t) for u in range(N)]
for a,b in zip(d,d[1:]): m.Add(a>=b)
m.Add(sum(x.values())>=int(32))
sv=cp_model.CpSolver(); sv.parameters.max_time_in_seconds=900; sv.parameters.num_workers=8
print('8 points, special >=',32,sv.StatusName(sv.Solve(m)),round(sv.WallTime(),1))
