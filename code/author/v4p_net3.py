# Theorem V for p = 3 (order 12), case k = 1: labelled search (encoding A, CP-SAT).
# Setting (notes/theorem_v.md, 12.5, p = 3): classes 1,2,3,4; relations t4=(a,b,c,0), t3=(a',b',0,d'), t2=(a'',0,c'',d'') (sum 0 at
# every point), w = t4+t3+t2 = (psi1,psi2,psi3,psi4), psi_i takes the value 0 on 6 lines and 1, 2 on 3 lines each
# (order 12), and (b,psi2), (c,psi3), (d',psi4), (a,psi1) have the distribution g(psi) independent of the first entry.
# Class 1: lines are (a, k), k one of the 4 points (e_k, c_k) of G; a' = a - e_k, psi1 = c_k.
# Point P = (line of class 2, line of class 3) = ((b,c2,eps2),(c,c3,eps3)).
#   class 1 label: (a, k) with a = -b-c, k unknown
#   class 4 label: (d', psi4, eps4) with d' = -a' - b' = -(a - e_k) - (c2 - b), psi4 = -c2-c3-c_k, eps4 unknown
# Conditions: every pair of classes -> the pair of labels determines the point.
# usage: python v4p_net3.py [12|9]      (9 = control: order 9, every psi value on 3 lines)
import sys, itertools, time
from ortools.sat.python import cp_model
p = 3
order = int(sys.argv[1]) if len(sys.argv) > 1 else 12
g = [2, 1, 1] if order == 12 else [1, 1, 1]
lab = [(s, c, e) for s in range(p) for c in range(p) for e in range(g[c])]          # labels of classes 2,3,4
gpts = [(c, e) for c in range(p) for e in range(g[c])]                               # the points of G (psi1 value, index)
def solve(evec, want_solution=False):
    ek = dict(zip(gpts, evec))
    mod = cp_model.CpModel()
    z = {}
    for R in lab:
        for C in lab:
            b, c2, _ = R; c, c3, _ = C
            vs = []
            for k in gpts:
                psi4 = (-c2 - c3 - k[0]) % p
                for e4 in range(g[psi4]):
                    z[R, C, k, e4] = mod.NewBoolVar(""); vs.append(z[R, C, k, e4])
            mod.AddExactlyOne(vs)
    def l1(R, C, k): return ((-R[0] - C[0]) % p, k)
    def l4(R, C, k, e4):
        a = (-R[0] - C[0]) % p
        return ((-(a - ek[k]) - (R[1] - R[0])) % p, (-R[1] - C[1] - k[0]) % p, e4)
    grp = {}
    for (R, C, k, e4), v in z.items():
        A = l1(R, C, k); D = l4(R, C, k, e4)
        for key in (("12", A, R), ("13", A, C), ("42", D, R), ("43", D, C), ("14", A, D)):
            grp.setdefault(key, []).append(v)
    for key, vs in grp.items():
        if len(vs) > 1: mod.AddAtMostOne(vs)
    sol = cp_model.CpSolver(); sol.parameters.num_workers = 2; sol.parameters.max_time_in_seconds = 600
    r = sol.Solve(mod)
    if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        pts = [(R, C, l1(R, C, k), l4(R, C, k, e4)) for (R, C, k, e4), v in z.items() if sol.Value(v)]
        ok = all(len({(q[i], q[j]) for q in pts}) == len(pts) for i in range(4) for j in range(i + 1, 4))
        return "SAT", ok, pts
    return sol.StatusName(r), None, None
t0 = time.time(); res = {}
for evec in itertools.product(range(p), repeat=len(gpts)):
    st, ok, pts = solve(evec)
    res.setdefault(st, []).append(evec)
    if st == "SAT" and not ok: print("BAD SOLUTION", evec)
print("order", order, "cases", p ** len(gpts), {k: len(v) for k, v in res.items()}, "time", round(time.time() - t0, 1))
if "SAT" in res:
    print("SAT e-vectors:", res["SAT"][:30])
