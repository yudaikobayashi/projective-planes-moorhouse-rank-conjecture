# Cross-check of the LP in glp.py with integer q (CP-SAT); an integer q for an LP-infeasible quadruple would be an inconsistency.
import sys, itertools
sys.argv=['glp.py','5','4']
src=open('glp.py',encoding='utf-8').read().split('# LP variables')[0]
exec(src)
from ortools.sat.python import cp_model
from collections import Counter
cells=list(itertools.product(range(p),repeat=3))
pairs=list(itertools.combinations(range(4),2))
cnt=Counter()
for t in cands:
    g=[G[x] for x in t]
    m=cp_model.CpModel(); q=[m.NewIntVar(0,400,'') for _ in cells]
    for (i,j) in pairs:
        for x in range(p):
            for y in range(p):
                m.Add(sum(q[v] for v,c in enumerate(cells) if (c+((-sum(c))%p,))[i]==x and (c+((-sum(c))%p,))[j]==y)==p*p*g[i][x]*g[j][y])
    s=cp_model.CpSolver(); s.parameters.num_workers=2; s.parameters.max_time_in_seconds=30
    r=s.Solve(m)
    form = all(sorted(gi)==[0,1,1,1,1] for gi in g)
    cnt[(form, s.StatusName(r))]+=1
print(cnt)
