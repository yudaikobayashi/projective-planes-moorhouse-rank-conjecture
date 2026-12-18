# k=2 type at p=7: word in T of plane delta_4=0. Components psi_1..psi_4 (fibres h_i, sum 28),
# pairwise independent over the 784 points, sum psi = 0.  Each h_i homometric to h0.
# Check feasibility (LP, then exact CP-SAT on integer counts) for h0 = cross and h0 = parallel pair (difference 1; differences 2, 3 follow by scaling).
import itertools, sys
import numpy as np
from scipy.optimize import linprog
from ortools.sat.python import cp_model
p, n = 7, 28

def comps(total, parts):
    if parts == 1:
        yield (total,); return
    for a in range(total + 1):
        for r in comps(total - a, parts - 1):
            yield (a,) + r
def autoc(h):
    return tuple(sum(h[y] * h[(y + d) % p] for y in range(p)) for d in range(p))
def shift(h, t):
    return tuple(h[(y - t) % p] for y in range(p))

def homclass(h0):
    a0 = autoc(h0)
    return [h for h in comps(n, p) if h[0] <= max(h0) and autoc(h) == a0]

def build(hs):
    cells = list(itertools.product(range(p), repeat=3))
    A = []; b = []
    def c4(c): return (-sum(c)) % p
    pairs = list(itertools.combinations(range(4), 2))
    for (i, j) in pairs:
        for a in range(p):
            for bb in range(p):
                row = [1 if ((c[i] if i < 3 else c4(c)) == a and (c[j] if j < 3 else c4(c)) == bb) else 0 for c in cells]
                A.append(row); b.append(hs[i][a] * hs[j][bb])
    return cells, np.array(A), np.array(b)

def lp_feasible(hs):
    cells, A, b = build(hs)
    r = linprog(np.zeros(len(cells)), A_eq=A, b_eq=b, bounds=(0, None), method="highs")
    return r.status == 0

def cp_feasible(hs):
    cells, A, b = build(hs)
    md = cp_model.CpModel()
    q = [md.NewIntVar(0, n * n, "") for _ in cells]
    for row, rhs in zip(A, b):
        md.Add(sum(q[k] for k in np.nonzero(row)[0]) == int(rhs))
    sv = cp_model.CpSolver(); sv.parameters.num_workers = 2; sv.parameters.max_time_in_seconds = 600
    st = sv.Solve(md)
    return sv.StatusName(st)

for name, h0 in [("cross", (16, 2, 2, 2, 2, 2, 2)), ("pair d=1", (9, 9, 2, 2, 2, 2, 2))]:
    cls = homclass(h0)
    print(name, "homometric class size", len(cls), "members up to shift:",
          sorted(set(min(shift(h, t) for t in range(p)) for h in cls)), flush=True)
    reps = sorted(set(min(shift(h, t) for t in range(p)) for h in cls))
    nfeas = 0; ntot = 0; status = {}
    for r1, r2, r3 in itertools.product(reps, repeat=3):
        for h4 in cls:
            hs = (r1, r2, r3, h4)
            ntot += 1
            f = lp_feasible(hs)
            st = cp_feasible(hs)
            status[st] = status.get(st, 0) + 1
            if f:
                nfeas += 1
                print("  LP feasible:", hs, "CP:", st, flush=True)
    print(name, "tuples", ntot, "LP feasible", nfeas, "CP statuses", status, flush=True)
