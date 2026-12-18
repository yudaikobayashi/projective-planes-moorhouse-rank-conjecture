# Proposition 10.2 (notes/counts.md): the least number of non-special triples in a t-set of
# points, for 3-uniform hypergraphs of "special" triples satisfying
# (a) two complete 4-sets sharing a triple => their union (a 5-set) is complete,
# (b) no complete (c+3)-set   (c = min(p,m) - 1: 3 for n = 20, 28; 2 for n = 12).
# A set is complete if all its triples are special.  CP-SAT maximises the number of special triples.
# usage: python local_counts.py t c [timelimit]
import sys, itertools as it
from ortools.sat.python import cp_model
t=int(sys.argv[1]); cmax=int(sys.argv[2]); tl=float(sys.argv[3]) if len(sys.argv)>3 else 600
M=cp_model.CpModel()
x={T:M.NewBoolVar('x%s'%(T,)) for T in it.combinations(range(t),3)}
c={}
for Q in it.combinations(range(t),4):
    v=M.NewBoolVar('c%s'%(Q,)); c[Q]=v
    tr=[x[T] for T in it.combinations(Q,3)]
    M.AddBoolAnd(tr).OnlyEnforceIf(v)
    M.AddBoolOr([v]+[u.Not() for u in tr])
for W in it.combinations(range(t),5):
    qs=list(it.combinations(W,4)); tr=[x[T] for T in it.combinations(W,3)]
    for Q,Q2 in it.combinations(qs,2):
        for u in tr:
            M.AddBoolOr([c[Q].Not(),c[Q2].Not(),u])
k=cmax+3
for W in it.combinations(range(t),k):
    tr=[x[T] for T in it.combinations(W,3)]
    M.Add(sum(tr)<=len(tr)-1)
M.Maximize(sum(x.values()))
S=cp_model.CpSolver(); S.parameters.num_workers=2; S.parameters.max_time_in_seconds=tl
r=S.Solve(M)
tot=len(x)
print('t',t,'c',cmax,'status',S.StatusName(r),'max special',S.ObjectiveValue(),'bound',S.BestObjectiveBound(),'triples',tot,
      'min nonspecial >=',tot-int(S.BestObjectiveBound()+1e-6),'found',tot-int(S.ObjectiveValue()),flush=True)
if r in (cp_model.OPTIMAL,cp_model.FEASIBLE):
    print(' non-special:',[T for T in x if not S.Value(x[T])])
