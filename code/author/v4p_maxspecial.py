# Maximum number of "special" triples on m points under
# (A) every link graph G_u is diamond-free: uyw,uyx,uyz,uwx,uwz special => uxz special
# (B) no (c+3)-set is complete (c = 3 for p >= 5, c = 2 for p = 3).
# usage: python v4p_maxspecial.py m c [timelimit]
import sys, itertools
from ortools.sat.python import cp_model
m_ = int(sys.argv[1]); c_ = int(sys.argv[2]); tl = float(sys.argv[3]) if len(sys.argv) > 3 else 120
V = range(m_)
mod = cp_model.CpModel()
t = {T: mod.NewBoolVar("t%d_%d_%d" % T) for T in itertools.combinations(V, 3)}
def s(*a): return t[tuple(sorted(a))]
for u in V:
    rest = [v for v in V if v != u]
    for y, w in itertools.combinations(rest, 2):
        r2 = [v for v in rest if v not in (y, w)]
        for x, z in itertools.combinations(r2, 2):
            mod.AddBoolOr([s(u, y, w).Not(), s(u, y, x).Not(), s(u, y, z).Not(), s(u, w, x).Not(), s(u, w, z).Not(), s(u, x, z)])
for S in itertools.combinations(V, c_ + 3):
    mod.AddBoolOr([t[T].Not() for T in itertools.combinations(S, 3)])
mod.Maximize(sum(t.values()))
sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = tl; sol.parameters.num_workers = 2
r = sol.Solve(mod)
tot = len(t)
print("m", m_, "c", c_, sol.StatusName(r), "max special", int(sol.ObjectiveValue()), "upper bound", sol.BestObjectiveBound(), "of", tot,
      "time", round(sol.WallTime(), 1))
if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    sp = [T for T in t if sol.Value(t[T])]
    deg = {}
    for T in sp:
        for pr in itertools.combinations(T, 2): deg[pr] = deg.get(pr, 0) + 1
    print(" pair degrees:", sorted(deg.values(), reverse=True)[:12], "...")
    print(" triples:", sp if len(sp) <= 60 else sp[:60])
