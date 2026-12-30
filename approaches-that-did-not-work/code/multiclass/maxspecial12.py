# Largest number of special triples on v points under: (A) no induced diamond in a link, and
# old rule (B): no 5 points with all 10 triples special / new rule (B'): no 4 points with all 4 triples special.
import itertools, sys
from ortools.sat.python import cp_model
def solve(v, rule, tl=120):
    M = cp_model.CpModel()
    T = {t: M.NewBoolVar(str(t)) for t in itertools.combinations(range(v), 3)}
    def s(a, b, c): return T[tuple(sorted((a, b, c)))]
    for u in range(v):
        rest = [x for x in range(v) if x != u]
        for y, w in itertools.combinations(rest, 2):
            for x, z in itertools.combinations([t for t in rest if t not in (y, w)], 2):
                M.AddBoolOr([s(u, y, w).Not(), s(u, y, x).Not(), s(u, y, z).Not(), s(u, w, x).Not(), s(u, w, z).Not(), s(u, x, z)])
    if rule == "old":
        for F in itertools.combinations(range(v), 5):
            M.AddBoolOr([T[t].Not() for t in itertools.combinations(F, 3)])
    else:
        for F in itertools.combinations(range(v), 4):
            M.AddBoolOr([T[t].Not() for t in itertools.combinations(F, 3)])
    M.Maximize(sum(T.values()))
    S = cp_model.CpSolver(); S.parameters.max_time_in_seconds = tl; S.parameters.num_workers = 8
    st = S.Solve(M)
    return S.StatusName(st), int(S.ObjectiveValue()), int(S.BestObjectiveBound())
for v in range(5, int(sys.argv[1]) + 1):
    for rule in ("old", "new"):
        print(v, rule, solve(v, rule), flush=True)
