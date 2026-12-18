# Another implementation of the LP of notes/lemma_x.md, Sec. 3.3: q(c1..c4) >= 0 (c4 = -(c1+c2+c3)) with the six 2-dim marginals p^2 g_i(ci) g_j(cj).
# Usage: python qcheck.py p m [nofilter]
# Prefilter (a necessary condition implied by the marginals): the distribution of psi1+psi2 = -(psi3+psi4), for the 3 splittings. With nofilter every quadruple goes to the LP.
# For every infeasible LP a rational Farkas certificate y (A^T y >= 0, b.y < 0) is constructed and checked in exact integer arithmetic.
# Quadruples for which rounding does not give a certificate are listed in qcheck_p_m.json and handled by qfix.py.
import sys, itertools, json
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog
p, m = int(sys.argv[1]), int(sys.argv[2])
nofilter = 'nofilter' in sys.argv
def comps(t, k):
    if k == 1: yield (t,); return
    for a in range(t, -1, -1):
        for r in comps(t - a, k - 1): yield (a,) + r
G = [g for g in comps(m, p) if max(g) < m]
cells = [c for c in itertools.product(range(p), repeat=4) if sum(c) % p == 0]
pairs = list(itertools.combinations(range(4), 2))
A = np.zeros((6 * p * p, len(cells)), dtype=np.int64)
for v, c in enumerate(cells):
    for k, (i, j) in enumerate(pairs):
        A[k * p * p + c[i] * p + c[j], v] = 1
def bvec(g):
    b = np.zeros(6 * p * p, dtype=np.int64)
    for k, (i, j) in enumerate(pairs):
        for x in range(p):
            for y in range(p):
                b[k * p * p + x * p + y] = p * p * g[i][x] * g[j][y]
    return b
def conv(a, b):
    return tuple(sum(a[x] * b[(z - x) % p] for x in range(p)) for z in range(p))
neg = lambda a: tuple(a[(-z) % p] for z in range(p))
quads = []
if nofilter:
    quads = list(itertools.product(range(len(G)), repeat=4))
else:
    C = {(i, j): conv(G[i], G[j]) for i in range(len(G)) for j in range(len(G))}
    byc = {}
    for (k, l), c in C.items(): byc.setdefault(c, []).append((k, l))
    for (i, j), c in C.items():
        for (k, l) in byc.get(neg(c), []):
            if C[(i, k)] == neg(C[(j, l)]) and C[(i, l)] == neg(C[(j, k)]):
                quads.append((i, j, k, l))
print('p m', p, m, '#g', len(G), '#quads', len(quads), flush=True)
def farkas(b):
    # min b.y  s.t.  A^T y >= 0,  -1 <= y <= 1
    r = linprog(b.astype(float), A_ub=-A.T.astype(float), b_ub=np.zeros(A.shape[1]), bounds=(-1, 1), method='highs')
    if r.status != 0 or r.fun > -1e-9: return False
    for D in (1, 2, 3, 4, 6, 8, 12, 24, 60, 120, 840, 2520, 27720, 10**6):
        y = np.array([round(Fraction(v).limit_denominator(D) * D) for v in r.x], dtype=object)
        if all(int(s) >= 0 for s in A.T.dot(y)) and int(b.astype(object).dot(y)) < 0:
            return True
    return False
feas, nocert, ninf = [], [], 0
for t in quads:
    g = [G[x] for x in t]
    b = bvec(g)
    r = linprog(np.zeros(len(cells)), A_eq=A.astype(float), b_eq=b.astype(float), bounds=(0, None), method='highs')
    if r.status == 0:
        feas.append(g)
    elif r.status == 2:
        ninf += 1
        if not farkas(b): nocert.append(g)
    else:
        print('LP status', r.status, g, flush=True); nocert.append(g)
print('LP infeasible', ninf, 'feasible', len(feas), 'infeasible without exact certificate', len(nocert), flush=True)
shapes = {}
for g in feas:
    key = tuple(sorted(tuple(sorted(x - min(gi) for x in gi)) for gi in g))
    shapes[key] = shapes.get(key, 0) + 1
print('feasible shapes', shapes)
# sum of u for the forms J +- x^u
us = set()
for g in feas:
    u = []
    for gi in g:
        vals = sorted(set(gi))
        if len(vals) == 2 and list(gi).count(vals[0] if (list(gi).count(vals[0]) == 1) else vals[1]) == 1:
            odd = vals[0] if list(gi).count(vals[0]) == 1 else vals[1]
            u.append(list(gi).index(odd))
        else: u = None; break
    if u is not None: us.add(sum(u) % p)
print('sum of u over feasible (J +- x^u forms):', us)
json.dump({'nocert': nocert, 'feas': feas}, open(f'qcheck_{p}_{m}{"_nf" if nofilter else ""}.json', 'w'))
