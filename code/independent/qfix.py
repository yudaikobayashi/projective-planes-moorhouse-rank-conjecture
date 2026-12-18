# Quadruples where qcheck.py's rounded certificate failed: (1) integer CP-SAT, (2) another Farkas certificate (normalised b.y = -1, rounded with larger denominators, checked exactly).
import sys, json, itertools
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog
from ortools.sat.python import cp_model
p, m = int(sys.argv[1]), int(sys.argv[2])
d = json.load(open(f'qcheck_{p}_{m}.json'))
cells = [c for c in itertools.product(range(p), repeat=4) if sum(c) % p == 0]
pairs = list(itertools.combinations(range(4), 2))
for g in d['nocert']:
    print('g', g, flush=True)
    md = cp_model.CpModel(); q = [md.NewIntVar(0, p*p*m*m, '') for _ in cells]
    A = np.zeros((6*p*p, len(cells))); b = np.zeros(6*p*p)
    for k, (i, j) in enumerate(pairs):
        for x in range(p):
            for y in range(p):
                idx = [v for v, c in enumerate(cells) if c[i] == x and c[j] == y]
                md.Add(sum(q[v] for v in idx) == p*p*g[i][x]*g[j][y])
                for v in idx: A[k*p*p + x*p + y, v] = 1
                b[k*p*p + x*p + y] = p*p*g[i][x]*g[j][y]
    s = cp_model.CpSolver(); s.parameters.num_workers = 2; s.parameters.max_time_in_seconds = 600
    print('  integer CP-SAT:', s.StatusName(s.Solve(md)), flush=True)
    # Farkas: normalise b.y = -1, A^T y >= 0
    r = linprog(np.zeros(len(b)), A_ub=-A.T, b_ub=np.zeros(A.shape[1]), A_eq=b.reshape(1, -1), b_eq=[-1], bounds=(None, None), method='highs-ipm')
    ok = False
    if r.status == 0:
        for D in (10**3, 10**4, 10**5, 10**6, 10**7, 10**8):
            y = [Fraction(v).limit_denominator(D) for v in r.x]
            if all(sum(y[rw] for rw in range(len(b)) if A[rw, col]) >= 0 for col in range(A.shape[1])) and sum(y[rw]*int(b[rw]) for rw in range(len(b))) < 0:
                ok = True; break
    print('  exact Farkas certificate:', ok, flush=True)
