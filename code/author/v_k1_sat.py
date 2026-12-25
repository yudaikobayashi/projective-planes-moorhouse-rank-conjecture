# k = 1 case of "three special 3-subnets, independent relations" for order 20 (p = 5).
# Lines of class 1,2,3,4 are labelled (a,psi1), (b,psi2), (c,psi3), (d',psi4), psi_i in F_5^* (order 20)
# or psi_i in F_5 (control, order 25).
# Point P = (row (b,c2), column (c,c3)).  a = -b-c, psi1 = F(P) unknown, psi4 = -c2-c3-F,
# a' = tau_F(a) with tau_f an affine map of slope in {1,2,3} (so that (a',psi1) and (a'',psi1) are bijective),
# d' = -a' - b',  b' = c2 - b.
# usage: python v_k1_sat.py [20|25] [fixlin]
import sys, itertools
from ortools.sat.python import cp_model
p = 5
order = int(sys.argv[1]) if len(sys.argv) > 1 else 20
PS = list(range(1, p)) if order == 20 else list(range(p))
taus = [(k, m) for k in (1, 2, 3) for m in range(p)]
rows = [(b, c2) for b in range(p) for c2 in PS]
cols = [(c, c3) for c in range(p) for c3 in PS]
m = cp_model.CpModel()
y = {(f, j): m.NewBoolVar(f"y{f}_{j}") for f in PS for j in range(len(taus))}
for f in PS:
    m.AddExactlyOne(y[f, j] for j in range(len(taus)))
x = {}; z = {}
lab1 = {}; lab4 = {}
for R in rows:
    for C in cols:
        b, c2 = R; c, c3 = C
        a = (-b - c) % p
        fs = []
        for f in PS:
            g = (-c2 - c3 - f) % p
            if g not in PS: continue
            v = m.NewBoolVar(""); x[R, C, f] = v; fs.append(v)
            zs = []
            for j, (k, mu) in enumerate(taus):
                w = m.NewBoolVar(""); z[R, C, f, j] = w; zs.append(w)
                m.AddImplication(w, v); m.AddImplication(w, y[f, j])
                ap = (k * a + mu) % p
                dp = (-ap - (c2 - b)) % p
                lab4[R, C, f, j] = (dp, g)
            m.Add(sum(zs) == v)
        m.AddExactlyOne(fs)
labels = [(u, s) for u in range(p) for s in PS]
# (1,2): fixed row, each class-1 label once
for R in rows:
    for (a0, f0) in labels:
        m.AddExactlyOne(x[R, C, f0] for C in cols if (-R[0] - C[0]) % p == a0 and (R, C, f0) in x)
for C in cols:
    for (a0, f0) in labels:
        m.AddExactlyOne(x[R, C, f0] for R in rows if (-R[0] - C[0]) % p == a0 and (R, C, f0) in x)
# (4,2), (4,3)
byrow = {}; bycol = {}; by14 = {}
for (R, C, f, j), l4 in lab4.items():
    byrow.setdefault((R, l4), []).append(z[R, C, f, j])
    bycol.setdefault((C, l4), []).append(z[R, C, f, j])
    a = (-R[0] - C[0]) % p
    by14.setdefault(((a, f), l4), []).append(z[R, C, f, j])
for R in rows:
    for l4 in labels:
        m.AddExactlyOne(byrow.get((R, l4), []))
for C in cols:
    for l4 in labels:
        m.AddExactlyOne(bycol.get((C, l4), []))
for l1 in labels:
    for l4 in labels:
        m.AddExactlyOne(by14.get((l1, l4), []))
s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = 500; s.parameters.num_workers = 4
r = s.Solve(m)
print("order", order, "status", s.StatusName(r), "time", round(s.WallTime(), 1))
if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    print("taus", {f: taus[j] for f in PS for j in range(len(taus)) if s.Value(y[f, j])})
    # verify it is a 4-net
    pts = []
    for R in rows:
        for C in cols:
            for f in PS:
                if (R, C, f) in x and s.Value(x[R, C, f]):
                    j = [j for j in range(len(taus)) if s.Value(z[R, C, f, j])][0]
                    pts.append((R, C, ((-R[0] - C[0]) % p, f), lab4[R, C, f, j]))
    ok = all(len({(q[i], q[j]) for q in pts}) == len(pts) for i in range(4) for j in range(i + 1, 4))
    print("points", len(pts), "is 4-net:", ok)
