# Second, independent encoding of the k = 1 case (CaDiCaL through PySAT, pairwise clauses written by hand).
# Differences from v_k1_sat.py: tau_f is an arbitrary permutation with a + tau_f(a) a permutation (affinity not assumed),
# the class-4 label is a separate variable, and "exactly one" is encoded as at-least-one + pairwise at-most-one.
# usage: python v_k1_sat2.py [20|25]
import sys, itertools, time
from pysat.solvers import Cadical153
p = 5
order = int(sys.argv[1]) if len(sys.argv) > 1 else 20
PS = list(range(1, p)) if order == 20 else list(range(p))
cnt = [0]
def new():
    cnt[0] += 1; return cnt[0]
cl = []
def exactly_one(vs):
    cl.append(list(vs))
    for i in range(len(vs)):
        for j in range(i + 1, len(vs)):
            cl.append([-vs[i], -vs[j]])
def amo(vs):
    for i in range(len(vs)):
        for j in range(i + 1, len(vs)):
            cl.append([-vs[i], -vs[j]])
rows = [(b, c2) for b in range(p) for c2 in PS]
cols = [(c, c3) for c in range(p) for c3 in PS]
labels = [(u, s) for u in range(p) for s in PS]
# tau[f][a][v]
tau = {(f, a, v): new() for f in PS for a in range(p) for v in range(p)}
for f in PS:
    for a in range(p): exactly_one([tau[f, a, v] for v in range(p)])
    for v in range(p): exactly_one([tau[f, a, v] for a in range(p)])
    for s in range(p):  # a + tau(a) = s exactly once
        exactly_one([tau[f, a, (s - a) % p] for a in range(p)])
X = {}; W = {}
for R in rows:
    for C in cols:
        b, c2 = R; c, c3 = C; a = (-b - c) % p
        fs = [f for f in PS if (-c2 - c3 - f) % p in PS]
        for f in fs: X[R, C, f] = new()
        exactly_one([X[R, C, f] for f in fs])
        for l4 in labels: W[R, C, l4] = new()
        exactly_one([W[R, C, l4] for l4 in labels])
        for f in fs:
            g = (-c2 - c3 - f) % p
            for v in range(p):
                dp = (-v - (c2 - b)) % p
                cl.append([-X[R, C, f], -tau[f, a, v], W[R, C, (dp, g)]])
# class 1 against classes 2, 3
for R in rows:
    for (a0, f0) in labels:
        amo([X[R, C, f0] for C in cols if (-R[0] - C[0]) % p == a0 and (R, C, f0) in X])
for C in cols:
    for (a0, f0) in labels:
        amo([X[R, C, f0] for R in rows if (-R[0] - C[0]) % p == a0 and (R, C, f0) in X])
# class 4 against classes 2, 3
for R in rows:
    for l4 in labels: amo([W[R, C, l4] for C in cols])
for C in cols:
    for l4 in labels: amo([W[R, C, l4] for R in rows])
# class 1 against class 4: two different points never share both labels
for (a0, f0) in labels:
    pts = [(R, C) for R in rows for C in cols if (-R[0] - C[0]) % p == a0 and (R, C, f0) in X]
    for l4 in labels:
        for i in range(len(pts)):
            for j in range(i + 1, len(pts)):
                P, Q = pts[i], pts[j]
                cl.append([-X[P[0], P[1], f0], -X[Q[0], Q[1], f0], -W[P[0], P[1], l4], -W[Q[0], Q[1], l4]])
t0 = time.time()
s = Cadical153(bootstrap_with=cl)
r = s.solve()
print("order", order, "vars", cnt[0], "clauses", len(cl), "satisfiable:", r, "time", round(time.time() - t0, 1))
if r:
    mdl = set(v for v in s.get_model() if v > 0)
    pts = []
    for R in rows:
        for C in cols:
            f = [f for f in PS if (R, C, f) in X and X[R, C, f] in mdl][0]
            l4 = [l for l in labels if W[R, C, l] in mdl][0]
            pts.append((R, C, ((-R[0] - C[0]) % p, f), l4))
    print("is 4-net:", all(len({(q[i], q[j]) for q in pts}) == len(pts) for i in range(4) for j in range(i + 1, 4)))
