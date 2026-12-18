# Exact Farkas certificate: find rational y with A^T y >= 0 (every q-variable column), b.y < 0.
# Float LP -> active set -> exact rational solve with free variables fixed to rounded floats -> exact check.
import itertools
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
def build(G, p):
    Sx = [[c for c in range(p) if G[i][c]] for i in range(4)]
    vars_ = [(c1, c2, c3, (-c1-c2-c3) % p) for c1 in Sx[0] for c2 in Sx[1] for c3 in Sx[2] if G[3][(-c1-c2-c3) % p]]
    rows, rhs = [], []
    for i, j in itertools.combinations(range(4), 2):
        for a in Sx[i]:
            for b in Sx[j]:
                rows.append([1 if (v[i] == a and v[j] == b) else 0 for v in vars_]); rhs.append(G[i][a]*G[j][b])
    return vars_, rows, rhs
def check(rows, rhs, y):
    n = len(rows[0]) if rows else 0
    for j in range(n):
        if sum(rows[k][j]*y[k] for k in range(len(rows)) if rows[k][j]) < 0: return False
    return sum(rhs[k]*y[k] for k in range(len(rows))) < 0
def solve_exact(Mx, rhsv, free_vals):
    # Mx: list of rows (Fractions) in unknowns 0..n-1; returns solution with free vars set to free_vals[j]
    n = len(free_vals); R = [list(r)+[rv] for r, rv in zip(Mx, rhsv)]
    piv = []; r = 0
    for c in range(n):
        pr = next((i for i in range(r, len(R)) if R[i][c] != 0), None)
        if pr is None: continue
        R[r], R[pr] = R[pr], R[r]
        inv = 1/R[r][c]; R[r] = [x*inv for x in R[r]]
        for i in range(len(R)):
            if i != r and R[i][c] != 0:
                f = R[i][c]; R[i] = [x - f*y for x, y in zip(R[i], R[r])]
        piv.append(c); r += 1
        if r == len(R): break
    for i in range(r, len(R)):
        if R[i][-1] != 0: return None
    y = [Fraction(v) for v in free_vals]; pset = set(piv)
    for i, c in enumerate(piv):
        y[c] = R[i][-1] - sum(R[i][j]*y[j] for j in range(n) if j not in pset)
    return y
def exact_farkas(G, p):
    vars_, rows, rhs = build(G, p)
    if not vars_: return True, "no variables"
    A = np.array(rows, float); b = np.array(rhs, float)
    r = linprog(np.zeros(len(vars_)), A_eq=A, b_eq=b, bounds=(0, None), method="highs")
    if r.status == 0: return False, "FEASIBLE"
    nr = len(rows)
    # minimise sum |y| (y = u - w) subject to A^T y >= 0, b.y = -1  -> sparse vertex
    c = np.ones(2*nr)
    Aub = np.hstack([-A.T, A.T]); bub = np.zeros(len(vars_))
    Aeq = np.hstack([b, -b])[None, :]
    r2 = linprog(c, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=[-1.0], bounds=(0, None), method="highs-ds")
    if r2.status != 0: return False, "certificate LP failed"
    yf = r2.x[:nr] - r2.x[nr:]
    for lim in (1, 2, 6, 12, 60, 360, 5040, 10**5):
        y = [Fraction(v).limit_denominator(lim) for v in yf]
        if check(rows, rhs, y): return True, "rounded den<=%d" % lim
    # active-set exact solve
    at = A.T @ yf
    act = [j for j in range(len(vars_)) if at[j] < 1e-7]
    zero = [k for k in range(nr) if abs(yf[k]) < 1e-12]
    Mx = [[Fraction(rows[k][j]) for k in range(nr)] for j in act] + [[Fraction(x) for x in rhs]]
    rv = [Fraction(0)]*len(act) + [Fraction(-1)]
    for k in zero:
        e = [Fraction(0)]*nr; e[k] = Fraction(1); Mx.append(e); rv.append(Fraction(0))
    for lim in (10**3, 10**6, 10**9):
        y = solve_exact(Mx, rv, [Fraction(v).limit_denominator(lim) for v in yf])
        if y is not None and check(rows, rhs, y): return True, "active-set exact"
    return False, "UNVERIFIED"
