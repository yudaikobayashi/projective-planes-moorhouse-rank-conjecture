# Theorem V for p = 3 (order 12), case k = 1: second encoding (CaDiCaL via PySAT, clauses by hand).
# Weaker assumptions than v4p_net3.py: the class-1 lines are labelled (a, psi1, eps) and a' is an ARBITRARY function
# of the label (no structure of G assumed).  The class-4 label (d', psi4, eps4) is a separate variable.
# psi_i = 0 on 6 lines, 1 and 2 on 3 lines each (order 12).  usage: python v4p_net3b.py [12|9]
import sys, time
from pysat.solvers import Cadical153
p = 3
order = int(sys.argv[1]) if len(sys.argv) > 1 else 12
g = [2, 1, 1] if order == 12 else [1, 1, 1]
lab = [(s, c, e) for s in range(p) for c in range(p) for e in range(g[c])]
cnt = [0]
def new():
    cnt[0] += 1; return cnt[0]
cl = []
def amo(vs):
    for i in range(len(vs)):
        for j in range(i + 1, len(vs)): cl.append([-vs[i], -vs[j]])
def exactly_one(vs):
    cl.append(list(vs)); amo(vs)
tau = {(L, v): new() for L in lab for v in range(p)}          # a'(class-1 line L) = v
for L in lab: exactly_one([tau[L, v] for v in range(p)])
X = {}; W = {}
for R in lab:
    for C in lab:
        a = (-R[0] - C[0]) % p
        l1s = [L for L in lab if L[0] == a]
        for L in l1s: X[R, C, L] = new()
        exactly_one([X[R, C, L] for L in l1s])
        for D in lab: W[R, C, D] = new()
        exactly_one([W[R, C, D] for D in lab])
        for L in l1s:
            psi4 = (-R[1] - C[1] - L[1]) % p
            for v in range(p):
                dp = (-v - (R[1] - R[0])) % p
                # X & tau -> W has first two entries (dp, psi4)
                cl.append([-X[R, C, L], -tau[L, v]] + [W[R, C, D] for D in lab if D[0] == dp and D[1] == psi4])
for R in lab:
    for L in lab: amo([X[R, C, L] for C in lab if (R, C, L) in X])
    for D in lab: amo([W[R, C, D] for C in lab])
for C in lab:
    for L in lab: amo([X[R, C, L] for R in lab if (R, C, L) in X])
    for D in lab: amo([W[R, C, D] for R in lab])
for L in lab:
    pts = [(R, C) for R in lab for C in lab if (R, C, L) in X]
    for D in lab:
        for i in range(len(pts)):
            for j in range(i + 1, len(pts)):
                P, Q = pts[i], pts[j]
                cl.append([-X[P[0], P[1], L], -X[Q[0], Q[1], L], -W[P[0], P[1], D], -W[Q[0], Q[1], D]])
t0 = time.time()
s = Cadical153(bootstrap_with=cl)
r = s.solve()
print("order", order, "vars", cnt[0], "clauses", len(cl), "satisfiable:", r, "time", round(time.time() - t0, 1))
if r:
    mdl = set(v for v in s.get_model() if v > 0)
    pts = []
    for R in lab:
        for C in lab:
            L = [L for L in lab if (R, C, L) in X and X[R, C, L] in mdl][0]
            D = [D for D in lab if W[R, C, D] in mdl][0]
            pts.append((R, C, L, D))
    print("is 4-net:", all(len({(q[i], q[j]) for q in pts}) == len(pts) for i in range(4) for j in range(i + 1, 4)))
